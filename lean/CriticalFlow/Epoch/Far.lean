-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Epoch.Persistence

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Regular

open Real

lemma weight_bound (x y : Space) {l : ℝ} (hl : 0 < l) :
    0 ≤ outerWeight x l y ∧ outerWeight x l y ≤ (l^4)⁻¹ := by
  unfold outerWeight
  split_ifs with h
  · exact ⟨by positivity, inv_anti₀ (by positivity) (pow_le_pow_left₀ hl.le h _)⟩
  · exact ⟨le_rfl,by positivity⟩

theorem far_integral {D : ℝ} (cz : RieszLocalization D) {x : Space} {l : ℝ} (hl : 0 < l)
    {u v : Space → Space} (hv : ∀ z, ‖v z‖ ≤ 1)
    (hi : Integrable (fun z => ‖u z-v z‖^2) volume)
    {M : ℝ} (hm : energy (u-v) univ ≤ M) :
    ∫ z, outerWeight x l z * ‖u z‖^2 ≤ 2*(D/l) + (2*(l^4)⁻¹)*M := by
  obtain ⟨hk,hk'⟩ := cz.1 x l hl
  have he : (∫ z, ‖u z-v z‖^2) ≤ M := by simpa [energy] using hm
  let w := outerWeight x l
  have hbound (z) : ‖w z * ‖u z‖^2‖ ≤ 2*w z + (2*(l^4)⁻¹)*‖u z-v z‖^2 := by
    obtain ⟨hw,hw'⟩ := weight_bound x z hl
    have hu : ‖u z‖ ≤ ‖u z-v z‖ + 1 := by linarith [norm_sub_norm_le (u z) (v z),hv z]
    have hu' : ‖u z‖^2 ≤ 2 + 2*‖u z-v z‖^2 := by
      nlinarith [norm_nonneg (u z),norm_nonneg (u z-v z),sq_nonneg (‖u z-v z‖-1)]
    unfold w
    rw [Real.norm_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu' hw, mul_le_mul_of_nonneg_right hw' (sq_nonneg (‖u z-v z‖))]
  apply le_trans (b := ∫ z, 2*w z + (2*(l^4)⁻¹)*‖u z-v z‖^2)
  · exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (norm_integral_le_of_norm_le ((hk.const_mul 2).add (hi.const_mul _))
        (Eventually.of_forall hbound)))
  unfold w
  rw [integral_add (hk.const_mul 2) (hi.const_mul _),integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hk' (by norm_num))
    (mul_le_mul_of_nonneg_left he (by positivity))

lemma three_half_sum {x y B : ℝ} (h : |x-y| ≤ B) :
    |x|^(3/2:ℝ) ≤ 4*|y|^(3/2:ℝ) + 4*B^(3/2:ℝ) := by
  have hb := (abs_nonneg _).trans h
  have hx : |x| ≤ |y|+B := by linarith [abs_sub_abs_le_abs_sub x y]
  have hh : (2:ℝ)^(3/2:ℝ) ≤ 4 := by
    have h' := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3/2:ℝ) ≤ 2)
    norm_num at h'
    exact h'
  rcases le_total B |y| with h'|h'
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (rpow_le_rpow (abs_nonneg _) (by linarith : |x| ≤ 2*|y|) (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [mul_rpow (by norm_num) (abs_nonneg _)]
    gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (rpow_le_rpow (abs_nonneg _) (by linarith : |x| ≤ 2*B) (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [mul_rpow (by norm_num) hb]
    gcongr

end Regular
end CriticalFlow
