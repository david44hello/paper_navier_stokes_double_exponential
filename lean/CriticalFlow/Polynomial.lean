-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Exponential

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- A nonnegative quantity uniformly dominated by a power on [2,∞). -/
def PolynomialBound (F : ℝ → ℝ) : Prop :=
  ∃ d : ℝ, 1 ≤ d ∧ ∀ x : ℝ, 2 ≤ x → 0 ≤ F x ∧ F x ≤ x^d

namespace PolynomialBound

theorem id_bound : PolynomialBound (fun x => x) :=
  ⟨1,le_rfl,fun x hx => ⟨by linarith,by simp⟩⟩

theorem constant {C : ℝ} (hc : 0 ≤ C) : PolynomialBound (fun _ => C) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  refine ⟨max 1 n,le_max_left _ _,fun x hx => ⟨hc,?_⟩⟩
  calc
    _ ≤ (2:ℝ)^n := hn.le
    _ ≤ x^n := by gcongr
    _ ≤ x^max (1:ℝ) n := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)

variable {F G : ℝ → ℝ}

theorem add (hf : PolynomialBound F) (hg : PolynomialBound G) :
    PolynomialBound (fun x => F x + G x) := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨e,he,hg⟩ := hg
  refine ⟨max d e + 1,by linarith [le_max_left d e],?_⟩
  intro x hx
  obtain ⟨h₀,h₁⟩ := hf x hx
  obtain ⟨h₂,h₃⟩ := hg x hx
  have hx' : 1 ≤ x := by linarith
  refine ⟨by positivity,?_⟩
  rw [rpow_add_one (by linarith : x ≠ 0)]
  have h₄ := rpow_le_rpow_of_exponent_le hx' (le_max_left d e)
  have h₅ := rpow_le_rpow_of_exponent_le hx' (le_max_right d e)
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ x^max d e)]

theorem mul (hf : PolynomialBound F) (hg : PolynomialBound G) :
    PolynomialBound (fun x => F x * G x) := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨e,he,hg⟩ := hg
  refine ⟨d+e,by linarith,?_⟩
  intro x hx
  rw [rpow_add (by linarith : 0 < x)]
  exact ⟨mul_nonneg (hf x hx).1 (hg x hx).1,
    mul_le_mul (hf x hx).2 (hg x hx).2 (hg x hx).1 (by positivity)⟩

theorem pow (hf : PolynomialBound F) (n : ℕ) : PolynomialBound (fun x => F x ^ n) := by
  induction n with
  | zero => simpa using (constant (C := 1) zero_le_one)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem rpow (hf : PolynomialBound F) {c : ℝ} (hc : 0 ≤ c) :
    PolynomialBound (fun x => (F x)^c) := by
  obtain ⟨d,hd,hf⟩ := hf
  refine ⟨max 1 (d*c),le_max_left _ _,?_⟩
  intro x hx
  refine ⟨Real.rpow_nonneg (hf x hx).1 _,?_⟩
  exact (rpow_le_rpow (hf x hx).1 (hf x hx).2 hc).trans
    (by rw [← rpow_mul (by linarith : 0 ≤ x)]
        exact rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _))

theorem scale {A : ℝ} (ha : 0 ≤ A) : PolynomialBound (fun x : ℝ => A*x^A) :=
  (constant ha).mul (id_bound.rpow ha)

end PolynomialBound
end CriticalFlow
