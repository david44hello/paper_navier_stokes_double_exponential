-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- Pigeonholing amongst the disjoint shells of Section 7. A finite budget
for every finite partial sum suffices even on an infinite index set. -/
theorem quiet_shell {ι : Type} (rad mass : ι → ℝ) {ε H : ℝ}
    (he : 0 < ε) (hH : 0 ≤ H) (budget : ∀ F : Finset ι, ∑ i ∈ F, mass i ≤ H) :
    ∃ R : ℝ, 20 ≤ R ∧ R ≤ 20 + 21 * (H / ε) ∧
    ∀ i, |rad i - R| ≤ 10 → mass i ≤ ε := by
  classical
  let N := ⌊H / ε⌋₊
  let R : ℕ → ℝ := fun j => 20+21*(j:ℝ)
  have hR (j : ℕ) (hj : j ∈ Finset.range (N+1)) :
      20 ≤ R j ∧ R j ≤ 20 + 21*(H/ε) := by
    have h : (j:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h' : (N:ℝ) ≤ H/ε := Nat.floor_le (by positivity)
    unfold R
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  by_contra! h
  have bad (j : ℕ) (hj : j ∈ Finset.range (N+1)) :
      ∃ i, |rad i - R j| ≤ 10 ∧ ε < mass i := h _ (hR j hj).1 (hR j hj).2
  have : Nonempty ι := ⟨(bad 0 (by simp)).choose⟩
  choose! f hf hm using bad
  have hinj : Set.InjOn f (↑(Finset.range (N+1)) : Set ℕ) := by
    intro j hj k hk heq
    have h₁ := abs_le.mp (hf j hj)
    have h₂ := abs_le.mp (hf k hk)
    rw [heq] at h₁
    unfold R at h₁ h₂
    rcases lt_trichotomy j k with hlt|he|hlt
    · have : (j:ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · exact he
    · have : (k:ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
  have hu := budget ((Finset.range (N+1)).image f)
  rw [Finset.sum_image hinj] at hu
  have hl := (Finset.sum_le_sum (s := Finset.range (N+1))
    (f := fun _ => ε) (g := fun j => mass (f j)) (fun j hj => (hm j hj).le)).trans hu
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hl
  exact ((div_lt_iff₀ he).mp (Nat.lt_floor_add_one (H/ε))).not_ge hl

end CriticalFlow
