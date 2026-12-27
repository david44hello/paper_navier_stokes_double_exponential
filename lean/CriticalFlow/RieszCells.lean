-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.CellPartition
public import CriticalFlow.BallAnalysis

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Counting

theorem cell_kernel (T : WholeRiesz) {k j : Site}
    (h : 6 < dist (point k) (point j))
    {y z : Space} (hy : y ∈ ball (point k) 2) (hz : z ∈ unitCube j) (v : Space) :
    |T.kernel (y-z) v - T.kernel (point k-z) v| ≤
      (32*T.coeff*siteKernel k j) * ‖v‖^2 := by
  obtain ⟨hfar,hw⟩ := far_separation h hz
  have hc := T.pos
  have hk := kernel_pos k j
  refine (T.regular _ _ _ _ hfar hy).trans ?_
  calc
    _ ≤ T.coeff * 2 * (16 * siteKernel k j) * ‖v‖^2 := by
      have hy' := (mem_ball.mp hy).le
      gcongr
    _ = _ := by ring

/-- The far contribution from one cube, before taking the time norm. -/
theorem cell_difference (T : WholeRiesz) {u : Velocity} {p : Pressure}
    (hu : ClassicalFlow u p (Ico (-1) 0))
    {k j : Site} (h : 6 < dist (point k) (point j))
    {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 0) {y : Space} (hy : y ∈ ball (point k) 2) :
    |T.op u (unitCube j) s y - T.op u (unitCube j) s (point k)| ≤
      (32*T.coeff*siteKernel k j) * energy (u s) (ball (point j) 1) := by
  have hrepr := T.far u p hu (point k) (unitCube j) (cube_measurable _)
    (fun _ hz => (far_separation h hz).1) s hs
  obtain ⟨hi,he⟩ := hrepr y hy
  obtain ⟨hi',he'⟩ := hrepr (point k) (mem_ball_self (by norm_num))
  have hc := T.pos
  have hk := kernel_pos k j
  have hcont := hu.continuous_slice (show s ∈ Ico (-1:ℝ) 0 from ⟨hs.1.le,hs.2⟩)
  have hd : IntegrableOn (fun z => ‖u s z‖^2) (ball (point j) 1) :=
    ((hcont.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (point j) 1)).mono_set ball_subset_closedBall
  rw [he,he',← integral_sub hi hi',← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  calc
    _ ≤ ∫ z in unitCube j, (32*T.coeff*siteKernel k j)*‖u s z‖^2 := by
      refine setIntegral_mono_on (Integrable.norm (hi.sub hi'))
        ((hd.mono_set (cube_ball j)).const_mul _) (cube_measurable j) ?_
      intro z hz
      rw [Real.norm_eq_abs]
      exact cell_kernel T h hy hz (u s z)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hd
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (cube_ball j)))
        (by positivity)

end Counting
end CriticalFlow
