-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Classes

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

/-- One scale for the test cylinder and another for the pressure split. -/
structure Scales (X r l : ℝ) : Prop where
  large : 64 ≤ X
  pos : 0 < r
  small : r ≤ (X^40)⁻¹
  relation : l = X^10*r

namespace Scales
variable {X r l : ℝ} (s : Scales X r l)
include s

lemma hp : 0 < X := by linarith [s.large]
lemma lp : 0 < l := by rw [s.relation]; have := s.hp; have := s.pos; positivity
lemma one : 1 ≤ X := by linarith [s.large]
lemma grows {i j : ℕ} (h : i ≤ j) : X^i ≤ X^j := pow_le_pow_right₀ s.one h

lemma order : 2*r ≤ l := by
  rw [s.relation]
  exact mul_le_mul_of_nonneg_right ((by linarith [s.large] : 2 ≤ X).trans
    (grow (by linarith [s.large]) (by decide))) s.pos.le

lemma upper : l ≤ (X^30)⁻¹ := by
  have := s.hp
  rw [s.relation]
  exact (mul_le_mul_of_nonneg_left s.small (pow_nonneg s.hp.le _)).trans_eq (by field_simp)

lemma le_one : l ≤ 1 := s.upper.trans (inv_le_one_of_one_le₀ (one_le_pow₀ s.one))

lemma volume {B : ℝ} (hb : 0 ≤ B) (hb' : B ≤ X) :
    r^2*(l^3*B) ≤ r^2/X^4 := by
  have hx := s.hp
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  calc
    _ ≤ ((X^30)⁻¹)^3*X := mul_le_mul (pow_le_pow_left₀ s.lp.le s.upper 3) hb' hb (by positivity)
    _ = (X^89)⁻¹ := by field_simp
    _ ≤ _ := inv_anti₀ (by positivity) (s.grows (by decide))

lemma far {B : ℝ} (hb : 0 ≤ B) (hb' : B ≤ X) :
    (2*X^3/l^2)^(3/2:ℝ) * (r^2*(r^3*B)) ≤ r^2/X^4 := by
  have hx := s.hp
  have hl := s.lp
  have hr := s.pos
  have hle : 2*X^3/l^2 ≤ (X^2/l)^2 := by
    rw [div_pow, ← pow_mul]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (by linarith [s.large] : 2 ≤ X)
      (pow_nonneg hx.le 3)).trans_eq (by ring)
  have hrpow : ((X^2/l)^2)^(3/2:ℝ) = (X^2/l)^3 := by
    rw [← rpow_natCast (X^2/l) 2,← rpow_mul (by positivity)]
    norm_num
  calc
    _ ≤ (X^2/l)^3*(r^2*(r^3*X)) := mul_le_mul
      ((rpow_le_rpow (by positivity) hle (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq hrpow)
      (by gcongr) (by positivity) (by positivity)
    _ = r^2/X^23 := by rw [s.relation]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (s.grows (by decide))

lemma short_cost {C A K : ℝ} (hc : 0 ≤ C) (hc' : C ≤ X)
    (ha : 0 ≤ A) (ha' : A ≤ X) (hk : 0 ≤ K) (hk' : K ≤ X) :
    C*((K+A)^2*l^2 + (A^2+A^3)*r^2/l + A^3*r^2) ≤ r/X^4 := by
  have hx := s.hp
  have hl := s.lp
  have hr := s.pos
  have hh : r*X^40 ≤ 1 := (le_div_iff₀ (by positivity : 0 < X^40)).mp (by rw [one_div]; exact s.small)
  have hm : X^2 ≤ X^3 := s.grows (by decide)
  have h₁ : X*((X+X)^2*l^2) ≤ 4*(r/X^6) := by
    rw [s.relation]
    field_simp
    linarith [mul_le_mul_of_nonneg_left (s.grows (by decide : 29 ≤ 40)) hr.le]
  have h₂ : X*((X^2+X^3)*r^2/l) ≤ 2*(r/X^6) := by
    rw [s.relation]
    field_simp
    linarith [s.large]
  have h₃ : X*(X^3*r^2) ≤ r/X^6 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left (s.grows (by decide : 10 ≤ 40)) hr.le]
  calc
    _ ≤ X*((X+X)^2*l^2 + (X^2+X^3)*r^2/l + X^3*r^2) := by gcongr
    _ ≤ 7*(r/X^6) := by linarith only [h₁,h₂,h₃]
    _ ≤ _ := by field_simp; nlinarith [s.large]

end Scales

end Inside
end CriticalFlow
