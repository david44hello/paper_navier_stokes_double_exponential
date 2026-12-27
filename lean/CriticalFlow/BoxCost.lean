-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Polynomial
public import CriticalFlow.BoxFlow

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Propagation

/-- A uniform bound for the loss at any final source. -/
def sourceCost (C P : ℝ) := C*P + C*(60*P)^C

theorem source_polynomial {C : ℝ} (hc : 1 ≤ C) {P : ℝ → ℝ} (hp : PolynomialBound P) :
    PolynomialBound (fun x => sourceCost C (P x)) := by
  have h : 0 ≤ C := by linarith
  exact ((PolynomialBound.constant h).mul hp).add
    ((PolynomialBound.constant h).mul
      (((PolynomialBound.constant (by norm_num : 0 ≤ (60:ℝ))).mul hp).rpow h))

theorem source_lower {P C : ℝ} (hp : 4 ≤ P) (hc : 1 ≤ C) :
    exp (-sourceCost C P) ≤ P^(-C) * exp (-C*(2+P+(40+40*P))^C) := by
  have hp' : 0 < P := by linarith
  have hC : 0 ≤ C := by linarith
  have h := log_le_sub_one_of_pos hp'
  rw [rpow_def_of_pos hp',← exp_add,exp_le_exp]
  unfold sourceCost
  have hx : (2+P+(40+40*P))^C ≤ (60*P)^C :=
    rpow_le_rpow (by positivity) (by linarith) hC
  linarith [mul_le_mul_of_nonneg_left hx hC,mul_le_mul_of_nonneg_left h hC]

/-- Once a dominates the source cost, the exponential loss on the faces
can be absorbed uniformly over all possible choices of the last cube. -/
theorem absorb_box {C : ℝ} (_hc : 0 < C) :
    ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a H Y Z : ℝ, a₀ ≤ a → H ≤ a → 0 ≤ Z →
    exp (-H) ≤ Y → Y ≤ C*a^10*exp (-10*a) + C*exp (C*a^2)*Z →
    exp (-((C+3)*a^2)) ≤ Z := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (polynomial_le_exp C 10 (b := 1) one_pos)
  let a₀ := max (max 2 C) r
  have h₀ : 2 ≤ a₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : C ≤ a₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨a₀,by linarith,?_⟩
  intro a H Y Z ha hH hz hl hu
  have ha' : 2 ≤ a := by linarith
  have ha₀ : 0 < a := by linarith
  have hb := hr a ((le_max_right _ _).trans ha)
  rw [one_mul] at hb
  have hf : C*a^10*exp (-10*a) ≤ exp (-2*a) := by
    apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  have hd : exp (-2*a) + exp (-2*a) < exp (-H) := by
    rw [← two_mul,show -H = (2*a-H)+(-2*a) by ring,exp_add]
    exact mul_lt_mul_of_pos_right (by linarith [add_one_le_exp (2*a-H)]) (exp_pos _)
  by_contra! h
  have hi : C*exp (C*a^2)*Z ≤ exp (-2*a) := by
    have hm : C ≤ exp a := by linarith [add_one_le_exp a]
    calc
      _ ≤ exp a * exp (C*a^2) * exp (-((C+3)*a^2)) := by gcongr
      _ ≤ _ := by rw [← exp_add,← exp_add,exp_le_exp]; nlinarith
  linarith

end Propagation
end CriticalFlow
