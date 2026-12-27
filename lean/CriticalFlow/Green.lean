-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Calculus

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

theorem compact_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    (hf : HasCompactSupport f) (i : Fin 3) : HasCompactSupport (dx f i) :=
  hf.fderiv_apply ℝ (direction i)

theorem mul_integrable {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport f) : Integrable (fun x => f x * g x) volume :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right (f' := g) hs)

theorem partial_ibp {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport f) (i : Fin 3) :
    (∫ x, f x * dx g i x) = - ∫ x, dx f i x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := direction i) (f := f) (g := g)
    (mul_integrable (smooth_dx hf i) hg (compact_dx hs i))
    (mul_integrable hf (smooth_dx hg i) hs)
    (mul_integrable hf hg hs)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- Spatial Green identity on the whole space. Compact support of only
the first factor is needed, so the second may be an unbounded weight. -/
theorem spatial_green {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport f) : (∫ x, f x * lap g x) = ∫ x, lap f x * g x := by
  simp only [lap,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => mul_integrable hf (smooth_dx (smooth_dx hg i) i) hs),
      integral_finsetSum _ (fun i _ => mul_integrable (smooth_dx (smooth_dx hf i) i)
        hg (compact_dx (compact_dx hs i) i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partial_ibp hf (smooth_dx hg i) hs i,
    partial_ibp (smooth_dx hf i) hg (compact_dx hs i) i,neg_neg]

/-- Smoothness in the full space implies smoothness on each time slice. -/
theorem smooth_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Space → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ ∞ (f t) := hf.comp (f := fun x : Space => (t,x)) (by fun_prop)

/-- Time derivative on a fixed spatial fiber. -/
theorem smooth_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Space → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x : Space) :
    ContDiff ℝ ∞ (fun t => f t x) := hf.comp (f := fun t : ℝ => (t,x)) (by fun_prop)

end CriticalFlow
