-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.RieszCells
public import CriticalFlow.LocalBootstrap

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open Real

namespace Counting

/-- Near cubes are controlled by Calderón–Zygmund. On a far cube,
subtract a pressure value first, then apply the bounded averaging
projection to that difference. -/
theorem centered_cell (T : WholeRiesz) (holder : CenteredHolder) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : Velocity) (p : Pressure),
    ClassicalFlow u p (Ico (-1) 0) → ∀ (k j : Site) (x : ℝ), x ∈ Ico (-1) 0 →
    pressureSize (centered (point k) (T.op u (unitCube j))) (tube k 2 x) ≤
      C * (siteKernel k j * fRow u x j) := by
  obtain ⟨D,hd,H⟩ := holder
  have hD := zero_le_one.trans hd
  have hc := T.pos
  refine ⟨1+2401*T.coeff+D*32*T.coeff,by linarith [mul_nonneg hD hc.le],?_⟩
  intro u p hu k j x hx
  have hk := kernel_pos k j
  have hf : 0 ≤ fRow u x j := cubic_nn _ _
  obtain ⟨hi,hb⟩ := T.bounded u p hu (unitCube j) (cube_measurable _) (point k) (point j)
    (cube_ball j) x hx
  rcases le_or_gt (dist (point k) (point j)) 6 with hr|hr
  · refine hb.trans ?_
    change T.coeff * fRow u x j ≤ _
    calc
      _ ≤ T.coeff * fRow u x j * (2401 * siteKernel k j) :=
        le_mul_of_one_le_right (by positivity) (short_weight hr)
      _ = 2401*T.coeff * (siteKernel k j * fRow u x j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hD hc.le]) (by positivity)
  · have hcont : ContinuousOn (Function.uncurry u)
        (Icc (-1) x ×ˢ closedBall (point j) 1) :=
      hu.velocity.continuousOn.mono (fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans_lt hx.2⟩,trivial⟩)
    have h := H (T.op u (unitCube j)) u (point j) (point k) (32*T.coeff*siteKernel k j)
      x (by positivity) hx hcont
      (fun s hs => T.slice_integrable u p hu _ (cube_measurable _) _ s
        ⟨hs.1,hs.2.trans hx.2⟩) hi
      (fun s hs _ hy => cell_difference T hu hr ⟨hs.1,hs.2.trans hx.2⟩ hy)
    refine h.trans ?_
    change D*(32*T.coeff*siteKernel k j)*fRow u x j ≤ _
    calc
      _ = D*32*T.coeff * (siteKernel k j * fRow u x j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Pressure subtraction and the convolution estimate of Section 7. -/
theorem pressure_row (T : WholeRiesz) (holder : CenteredHolder)
    (mink : PressureMinkowski) : PressureRow := by
  obtain ⟨C,hc,H⟩ := centered_cell T holder
  refine ⟨C,hc,?_⟩
  intro u p hu k x hx hsum
  obtain ⟨hh,h⟩ := T.representation u p hu (point k)
  obtain ⟨hi,hlim⟩ := h x hx
  obtain ⟨hmain,hdisj⟩ := cube_partition
  have hl := hlim unitCube cube_measurable hdisj hmain
  refine ⟨averagePressure (point k) p,hh,hi,?_⟩
  apply le_of_tendsto' hl
  intro F
  let q (j : Site) := centered (point k) (T.op u (unitCube j))
  have hint (j : Site) : IntegrableOn (density (q j) (3/2)) (tube k 2 x) :=
    (T.bounded u p hu _ (cube_measurable j) _ _ (cube_ball j) x hx).1
  refine (mink q F (tube k 2 x) (fun j _ => hint j)).trans ?_
  calc
    _ ≤ ∑ j ∈ F, C*(siteKernel k j * fRow u x j) :=
      Finset.sum_le_sum fun j _ => H u p hu k j x hx
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum F
        (fun j _ => mul_nonneg (kernel_pos _ _).le (cubic_nn _ _))) (zero_le_one.trans hc)

/-- Reduction of Proposition 7.1 to the open-slab splitting, with the
analytic inputs stated explicitly. -/
theorem count_of_split (js : JiaSverak21) (sc : ClassicalScaling)
    (cal : CompactCylinderCalculus) (en : CutoffEnergyInequality)
    (half : HalfScaleNorms) (sob : BallSobolev)
    (hold : ∃ D : ℝ, 1 ≤ D ∧ HolderOnBalls D)
    (T : WholeRiesz) (holder : CenteredHolder) (mink : PressureMinkowski)
    (sp : TailSplitting) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → SingularCount a :=
  counting_of_shell js sc (shell_energy cal en half sob hold sp (pressure_row T holder mink))

end Counting
end CriticalFlow
