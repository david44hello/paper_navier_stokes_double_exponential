-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

private def nestedSol (M b q : ℝ) (k : ℕ) : ℝ :=
  M / (1 - q) + b * q / (1 - q) ^ 2 + (b / (1 - q)) * k

private lemma nestedSol_zero (M b q : ℝ) :
    nestedSol M b q 0 = M / (1 - q) + b * q / (1 - q) ^ 2 := by
  rw [nestedSol, Nat.cast_zero, mul_zero, add_zero]

private lemma nestedSol_nonneg {M b q : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ) : 0 ≤ nestedSol M b q k := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq'.le
  rw [nestedSol]
  exact add_nonneg
    (add_nonneg (div_nonneg hM h1q) (div_nonneg (mul_nonneg hb hq) (pow_nonneg h1q 2)))
    (mul_nonneg (div_nonneg hb h1q) (Nat.cast_nonneg k))

private lemma nestedSol_eq (M b : ℝ) {q : ℝ} (hq' : q < 1) (k : ℕ) :
    nestedSol M b q k = M + b * k + q * nestedSol M b q (k + 1) := by
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq').ne'
  simp only [nestedSol, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private lemma sub_nestedSol_step {x : ℕ → ℝ} {M b q : ℝ} (hq' : q < 1)
    (hstep : ∀ k : ℕ, x k ≤ M + b * k + q * x (k + 1)) (k : ℕ) :
    x k - nestedSol M b q k ≤ q * (x (k + 1) - nestedSol M b q (k + 1)) := by
  calc
    x k - nestedSol M b q k
      ≤ (M + b * k + q * x (k + 1)) - (M + b * k + q * nestedSol M b q (k + 1)) := by
        rw [nestedSol_eq M b hq' k]
        gcongr
        exact hstep k
    _ = q * (x (k + 1) - nestedSol M b q (k + 1)) := by ring

private lemma sub_nestedSol_zero_le {x : ℕ → ℝ} {M b q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hstep : ∀ k : ℕ, x k ≤ M + b * k + q * x (k + 1)) (n : ℕ) :
    x 0 - nestedSol M b q 0 ≤ q ^ n * (x n - nestedSol M b q n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
  | succ n ih =>
    calc
      x 0 - nestedSol M b q 0
        ≤ q ^ n * (x n - nestedSol M b q n) := ih
      _ ≤ q ^ n * (q * (x (n + 1) - nestedSol M b q (n + 1))) :=
          mul_le_mul_of_nonneg_left (sub_nestedSol_step hq' hstep n) (pow_nonneg hq n)
      _ = q ^ (n + 1) * (x (n + 1) - nestedSol M b q (n + 1)) := by
          rw [pow_succ, mul_assoc]

/-- Uniform bound for the nested-cylinder recurrence. For each fixed time
the sequence has some upper bound, but that bound need not be uniform in time. -/
theorem nested_bound {x : ℕ → ℝ} {M b q : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hq' : q < 1) (hbounded : BddAbove (Set.range x))
    (hstep : ∀ k : ℕ, x k ≤ M + b*k + q*x (k+1)) :
    x 0 ≤ M/(1-q) + b*q/(1-q)^2 := by
  obtain ⟨B, hB⟩ := bddAbove_def.mp hbounded
  have hbound : ∀ n : ℕ, x 0 - nestedSol M b q 0 ≤ q ^ n * B := fun n =>
    have hxn : x n - nestedSol M b q n ≤ B :=
      (sub_le_self (x n) (nestedSol_nonneg hM hb hq hq' n)).trans (hB (x n) (mem_range_self n))
    (sub_nestedSol_zero_le hq hq' hstep n).trans
      (mul_le_mul_of_nonneg_left hxn (pow_nonneg hq n))
  have hlim : Tendsto (fun n : ℕ ↦ q ^ n * B) atTop (𝓝 0) := by
    rw [← zero_mul B]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const B
  rw [← nestedSol_zero M b q]
  exact sub_nonpos.mp (ge_of_tendsto hlim (Eventually.of_forall hbound))

end CriticalFlow
