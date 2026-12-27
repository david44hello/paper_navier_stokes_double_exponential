-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Annuli

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- An explicit count strictly above the available cubic mass budget.
The prefactor K accounts for starting at a polynomially smaller radius. -/
theorem geometric_cost {A K D : ℝ} (hA : 2 ≤ A) (hK : A ≤ K) (hD : 1 ≤ D) :
    ∃ n : ℕ, A^3 * exp (D*K) < n ∧ K * (2*K)^n ≤ exp (exp ((D+7)*K)) := by
  have hA0 : 0 < A := by linarith
  have hK0 : 0 < K := by linarith
  have hD0 : 0 < D := by linarith
  let w := A^3 * exp (D*K)
  let n := ⌊w⌋₊ + 1
  refine ⟨n, ?_, ?_⟩
  · unfold n
    push_cast
    exact Nat.lt_floor_add_one w
  have ha : A ≤ exp K := by linarith [add_one_le_exp K]
  have hw : w ≤ exp ((D+3)*K) := by
    calc
      _ ≤ exp K ^ 3 * exp (D*K) := by unfold w; gcongr
      _ = _ := by rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
  have hs : 1 ≤ exp ((D+3)*K) := one_le_exp_iff.mpr (by positivity)
  have ht : 2 ≤ exp K := by linarith
  have hn : (n : ℝ) ≤ exp ((D+4)*K) := by
    calc
      _ ≤ w + 1 := by
        unfold n
        push_cast
        exact add_le_add_left (Nat.floor_le (by unfold w; positivity)) _
      _ ≤ exp ((D+3)*K) * 2 := by linarith
      _ ≤ exp ((D+3)*K) * exp K := by gcongr
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hm : 1 ≤ exp ((D+4)*K) := one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ exp K * exp (2*K) ^ n := by
      have h₁ : K ≤ exp K := by linarith [add_one_le_exp K]
      have h₂ : 2*K ≤ exp (2*K) := by linarith [add_one_le_exp (2*K)]
      gcongr
    _ = exp (K + n * (2*K)) := by rw [exp_add, exp_natCast_mul]
    _ ≤ exp (3*K * exp ((D+4)*K)) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hn hK0.le,
        mul_le_mul_of_nonneg_left hm hK0.le]
    _ ≤ exp (exp (3*K) * exp ((D+4)*K)) := by
      gcongr
      linarith [add_one_le_exp (3*K)]
    _ = _ := by rw [← exp_add]; congr 2; ring

/-- Summation at any polynomial ratio K yields a uniform double exponential.
The parameter R is the largest radius used. -/
theorem double_exp_from_annuli (N : ℝ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : Space → Space) (Ω : Set Space) (x : Space)
      (R K μ A : ℝ), 0 < R → 2 ≤ A → A ≤ K → K ≤ A^N → 0 < μ → μ ≤ 1 →
      IntegrableOn (fun y => ‖v y‖^3) Ω volume → cubeMass v Ω ≤ A^3 →
      (∀ r : ℝ, 0 < r → r ≤ R → r * ‖v x‖ > μ →
        annulus x r (K*r) ⊆ Ω ∧ r * exp (-K) ≤ energy v (annulus x r (K*r))) →
      K * (R * ‖v x‖) ≤ doubleExp C A := by
  obtain ⟨D,hD,hbudget⟩ := speed_from_annuli
  let C := max N (D+7)
  have hCN : N ≤ C := le_max_left _ _
  have hCD : D+7 ≤ C := le_max_right _ _
  refine ⟨C, hN.trans hCN, ?_⟩
  intro v Ω x R K μ A hR hA hK hKN hμ hμ' hi ha h
  have hK0 : 0 < K := by linarith
  obtain ⟨n,h₁,h₂⟩ := geometric_cost hA hK hD
  have hd := hbudget v Ω x R K μ A hR (hA.trans hK) hμ hi ha h n h₁
  calc
    _ ≤ K * (μ * (2*K)^n) := by gcongr
    _ ≤ K * (1 * (2*K)^n) := by gcongr
    _ ≤ exp (exp ((D+7)*K)) := by simpa using h₂
    _ ≤ doubleExp C A := by
      have hh := hKN.trans (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ A) hCN)
      unfold doubleExp
      exact exp_le_exp.mpr (exp_le_exp.mpr
        (mul_le_mul hCD hh hK0.le (by linarith)))

end CriticalFlow
