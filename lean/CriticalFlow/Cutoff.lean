-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.FaceGeometry
public import CriticalFlow.Product

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

theorem gradSq_nonneg (v : Space → Space) (x : Space) : 0 ≤ gradSq v x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dx_le_grad (v : Space → Space) (i : Fin 3) (x : Space) :
    ‖dx v i x‖ ≤ √(gradSq v x) := by
  rw [← Real.sqrt_sq (norm_nonneg (dx v i x))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => ‖dx v j x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

namespace Slab

/-- Hypotheses after taking a smooth extension of the field. -/
structure Extended (v : Velocity) (S P a b : ℝ) : Prop where
  sm : ContDiff ℝ ∞ (Function.uncurry v)
  compact : HasCompactSupport (Function.uncurry v)
  diff : ∀ t ∈ Icc 0 S, ∀ x ∈ box a,
    ‖backward v t x‖ ≤ b * √(gradSq (v t) x) + P * ‖v t x‖
  size : ∀ t ∈ Icc 0 S, ∀ x ∈ box a, ‖v t x‖ + √(gradSq (v t) x) ≤ P

variable {v : Velocity} {S P a b C : ℝ} {χ : Space → ℝ}

theorem trunc_smooth (hχ : Cutoff (box a) χ C) (hv : Extended v S P a b) :
    ContDiff ℝ ∞ (Function.uncurry (truncateSpace χ v)) :=
  (hχ.smooth.comp contDiff_snd).smul hv.sm

theorem trunc_compact (χ : Space → ℝ) (hv : Extended v S P a b) :
    HasCompactSupport (Function.uncurry (truncateSpace χ v)) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hv.compact] with z hz
  have h : v z.1 z.2 = 0 := hz
  simp [Function.uncurry_def,truncateSpace,h]

theorem trunc_supp (hχ : Cutoff (box a) χ C) (v : Velocity) (t : ℝ) :
    tsupport (truncateSpace χ v t) ⊆ box a := by
  apply Subset.trans _ hχ.supp
  apply closure_mono
  intro x hx
  change χ x ≠ 0
  intro hh
  exact hx (by simp [truncateSpace,hh])

theorem off_box (hχ : Cutoff (box a) χ C) {x : Space} (hx : x ∉ box a)
    (v : Velocity) (t : ℝ) :
    truncateSpace χ v t x = 0 ∧ gradSq (truncateSpace χ v t) x = 0 ∧
      backward (truncateSpace χ v) t x = 0 := by
  let w := truncateSpace χ v
  have h₀ (s : ℝ) : x ∉ tsupport (w s) := fun h => hx (trunc_supp hχ v s h)
  have hw (s : ℝ) : w s x = 0 := by
    by_contra h
    exact h₀ s (subset_closure (show x ∈ Function.support (w s) from h))
  have hdx (i : Fin 3) : x ∉ tsupport (dx (w t) i) :=
    fun h => h₀ t (tsupport_fderiv_apply_subset ℝ (direction i) h)
  have h₁ (i : Fin 3) : dx (w t) i x = 0 := by
    rw [dx,fderiv_of_notMem_tsupport ℝ (h₀ t)]
    rfl
  have h₂ : lap (w t) x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dx,fderiv_of_notMem_tsupport ℝ (hdx i)]
    rfl
  change w t x = 0 ∧ gradSq (w t) x = 0 ∧ backward w t x = 0
  simp [backward,hw,h₂,gradSq,h₁]

theorem trunc_le (hχ : Cutoff (box a) χ C) (v : Velocity) (t : ℝ) (x : Space) :
    ‖truncateSpace χ v t x‖ ≤ ‖v t x‖ := by
  rw [truncateSpace,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ.range x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.range x).2

theorem trunc_grad (hχ : Cutoff (box a) χ C) (hv : Extended v S P a b) (hC : 1 ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 S) {x : Space} (hx : x ∈ box a) :
    gradSq (truncateSpace χ v t) x ≤ 12*C^2*P^2 := by
  have h := hv.size t ht x hx
  have hv' : ‖v t x‖ ≤ P := by linarith [Real.sqrt_nonneg (gradSq (v t) x)]
  have hp : 0 ≤ P := (norm_nonneg _).trans hv'
  have hc : 0 ≤ C := by linarith
  have hd (i : Fin 3) : ‖dx (v t) i x‖ ≤ P := by
    linarith [dx_le_grad (v t) i x,norm_nonneg (v t x)]
  have hh (i : Fin 3) : ‖dx (truncateSpace χ v t) i x‖ ≤ 2*C*P := by
    unfold truncateSpace
    rw [dx_product hχ.smooth (smooth_slice hv.sm t)]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hχ.range x).1]
    have h₁ := mul_le_mul (hχ.range x).2 (hd i) (norm_nonneg _) zero_le_one
    have h₂ := mul_le_mul (hχ.first i x) hv' (norm_nonneg _) hc
    nlinarith
  calc
    _ ≤ ∑ _i : Fin 3, (2*C*P)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hh i) _
    _ = _ := by simp; ring

end Slab
end CriticalFlow
