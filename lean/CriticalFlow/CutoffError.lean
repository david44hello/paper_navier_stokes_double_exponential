-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Cutoff

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

theorem gradSq_congr {f g : Space → Space} {x : Space} (h : f =ᶠ[𝓝 x] g) :
    gradSq f x = gradSq g x := by
  unfold gradSq dx
  rw [h.fderiv_eq]

theorem lap_congr {f g : Space → Space} {x : Space} (h : f =ᶠ[𝓝 x] g) :
    lap f x = lap g x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h' : dx f i =ᶠ[𝓝 x] dx g i := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    change f =ᶠ[𝓝 y] g at hy
    unfold dx
    rw [hy.fderiv_eq]
  unfold dx at *
  rw [h'.fderiv_eq]

namespace Slab

variable {v : Velocity} {S P a b C : ℝ} {χ : Space → ℝ}

theorem on_plateau (hχ : Cutoff (box a) χ C) (ha : 1 ≤ a) {x : Space} (hx : x ∈ plateau a)
    (v : Velocity) (t : ℝ) :
    truncateSpace χ v t x = v t x ∧ gradSq (truncateSpace χ v t) x = gradSq (v t) x ∧
      backward (truncateSpace χ v) t x = backward v t x := by
  have hc := hχ.plateau x (buffer ha hx)
  have hx' (s : ℝ) : truncateSpace χ v s =ᶠ[𝓝 x] v s := by
    filter_upwards [hc] with y hy
    simp [truncateSpace,hy]
  have he (s : ℝ) : truncateSpace χ v s x = v s x := (hx' s).eq_of_nhds
  exact ⟨he _,gradSq_congr (hx' t),by simp [backward,he,lap_congr (hx' t)]⟩

theorem rough_error (hχ : Cutoff (box a) χ C) (hv : Extended v S P a b)
    (hC : 1 ≤ C) (hp : 1 ≤ P) (hb : b ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 S)
    {x : Space} (hx : x ∈ box a) :
    ‖backward (truncateSpace χ v) t x‖ ≤ 8*C*P^2 := by
  have hc : 0 ≤ C := by linarith
  have hp' : 0 ≤ P := by linarith
  have hsize := hv.size _ ht _ hx
  have hsize' : ‖v t x‖ ≤ P := by linarith [sqrt_nonneg (gradSq (v t) x)]
  have h₁ : ‖χ x • backward v t x‖ ≤ P^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ.range x).1]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hχ.range x).2).trans
    have hdiff := hv.diff _ ht _ hx
    have h := sqrt_nonneg (gradSq (v t) x)
    nlinarith [mul_le_mul_of_nonneg_right (hb.trans hp) h,
      mul_le_mul_of_nonneg_left hsize hp']
  have h₂ : ‖lap χ x • v t x‖ ≤ C*P := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hχ.second x) hsize' (norm_nonneg _) hc
  have h₃ : ‖∑ i, (2 * dx χ i x) • dx (v t) i x‖ ≤ 6*C*P := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, 2*C*P := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ.first i x) (by norm_num))
          (by linarith [dx_le_grad (v t) i x,norm_nonneg (v t x)]) (norm_nonneg _) (by positivity)
      _ = _ := by simp; ring
  rw [backward_product hχ.smooth hv.sm]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  linarith [mul_le_mul_of_nonneg_right hC (sq_nonneg P),
    mul_le_mul_of_nonneg_left (show P ≤ P^2 by nlinarith) hc]

def loss (C P a : ℝ) : Pressure := fun _ => (box a).indicator
  (fun _ => (8*C*P^2)^2 * Real.exp (4*a))

theorem loss_nonneg (C P a t : ℝ) (x : Space) : 0 ≤ loss C P a t x :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

theorem cutoff_ineq (hχ : Cutoff (box a) χ C) (hv : Extended v S P a b)
    (ha : 100 ≤ a) (hC : 1 ≤ C) (hp : 1 ≤ P) (hb : b ≤ 1) (hS : S ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 S) {x : Space} (hx : x ∈ envelope a) :
    ‖backward (truncateSpace χ v) t x‖^2 ≤ 3*b^2*gradSq (truncateSpace χ v t) x +
      3*P^2*‖truncateSpace χ v t x‖^2 + loss C P a t x / Real.exp (g S a t x) := by
  have hl := div_nonneg (loss_nonneg C P a t x) (exp_pos (g S a t x)).le
  by_cases hbox : x ∈ box a
  · by_cases hpl : x ∈ plateau a
    · obtain ⟨hw,hd,he⟩ := on_plateau hχ (by linarith) hpl v t
      rw [hw,hd,he]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hv.diff _ ht _ hbox) 2
      have hg := gradSq_nonneg (v t) x
      have h₂ := sq_nonneg (b * √(gradSq (v t) x) - P * ‖v t x‖)
      have h₃ := sq_sqrt hg
      linarith only [hl,h,h₂,congrArg (fun y => b^2*y) h₃,
        mul_nonneg (sq_nonneg b) hg, mul_nonneg (sq_nonneg P) (sq_nonneg ‖v t x‖)]
    · have h := pow_le_pow_left₀ (norm_nonneg _) (rough_error hχ hv hC hp hb ht hbox) 2
      apply le_add_of_nonneg_of_le
      · exact add_nonneg (mul_nonneg (by positivity) (gradSq_nonneg _ _)) (by positivity)
      · rw [loss,indicator_of_mem hbox,le_div_iff₀ (exp_pos _)]
        exact mul_le_mul h (exp_le_exp.mpr (face_weight ha hS ht hx hpl))
          (exp_pos _).le (sq_nonneg _)
  · obtain ⟨h1,h2,h3⟩ := off_box hχ hbox v t
    simpa only [h1,h2,h3,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_add] using hl

end Slab
end CriticalFlow
