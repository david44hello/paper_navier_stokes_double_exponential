-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.RunningEnergy
public import CriticalFlow.Slice

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Counting

/-- Internal Section 7 splitting target. -/
def TailSplitting : Prop :=
  ∃ C b : ℝ, 1 ≤ C ∧ 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
    ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Ico (-1) 0) →
    ∃ v : Velocity, ContinuousOn (Function.uncurry v) (region univ 0) ∧
      (∀ z ∈ region univ 0, ‖v z.1 z.2‖ ≤ C*a) ∧
      IntegrableOn (density (u-v) (10/3)) (region univ 0) ∧
      moment (u-v) (10/3) (region univ 0) ≤ (C * initialTail u a)^(5/3:ℝ)

/-- Internal Section 7 pressure target. The convergence premise prevents
an infinite sum from being interpreted as zero. -/
def PressureRow : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : Velocity) (p : Pressure),
    ClassicalFlow u p (Ico (-1) 0) → ∀ (k : Site) (x : ℝ), x ∈ Ico (-1) 0 →
    Summable (fun j => siteKernel k j * fRow u x j) →
    ∃ h : ℝ → ℝ, ContDiffOn ℝ ∞ h (Ioo (-1) 0) ∧
      IntegrableOn (density (gauge p h) (3/2)) (tube k 2 x) ∧
      pressureSize (gauge p h) (tube k 2 x) ≤ C * pressureSum (fRow u x) k

lemma tube_subset {x : ℝ} (hx : x ≤ 0) (k : Site) (r : ℝ) :
    tube k r x ⊆ region univ 0 :=
  fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans_le hx⟩, trivial⟩

lemma local_integrable {u : Velocity} (hu : smooth u univ (Ico (-1) 0))
    {x : ℝ} (hx : x ∈ Ico (-1:ℝ) 0) {p : ℝ} (hp : 0 ≤ p)
    (k : Site) (r : ℝ) : IntegrableOn (density u p) (tube k r x) := by
  have hc : ContinuousOn (Function.uncurry u) (Icc (-1) x ×ˢ closedBall (point k) r) :=
    hu.continuousOn.mono (fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans_lt hx.2⟩,trivial⟩)
  exact ((hc.norm.rpow_const (fun _ _ => Or.inr hp)).integrableOn_compact
    (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)

theorem pressure_cont {p : Pressure} (hp : smooth p univ (Ico (-1) 0))
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Ioo (-1) 0))
    {x : ℝ} (hx : x < 0) (k : Site) (r : ℝ) :
    ContinuousOn (Function.uncurry (gauge p h)) (tube k r x) :=
  (hp.continuousOn.mono (show tube k r x ⊆ (Ico (-1) 0 ×ˢ univ) from
    fun _ hz => ⟨⟨hz.1.1.le,hz.1.2.trans hx⟩,trivial⟩)).sub
    (hh.continuousOn.comp continuousOn_fst (fun _ hz => ⟨hz.1.1,hz.1.2.trans hx⟩))

end Counting
end CriticalFlow
