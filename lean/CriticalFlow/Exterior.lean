-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Radial

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- From an ℓ^p budget, each term is bounded by a common finite constant. -/
theorem bounded_input {g : Site → ℝ} {p H : ℝ} (hp : 1 ≤ p)
    (hB : ∀ F : Finset Site, ∑ j ∈ F, (g j)^p ≤ H) (j : Site) : g j ≤ H + 1 := by
  have hH : 0 ≤ H := by simpa using hB ∅
  have h₁ : g j ^ p ≤ H := by simpa using hB {j}
  rcases le_total (g j) 1 with h|h
  · linarith
  have h₂ := Real.rpow_le_rpow_of_exponent_le h hp
  rw [Real.rpow_one] at h₂
  linarith

theorem kernel_sum {W : ℝ} {g : Site → ℝ} {B : ℝ} (hg : ∀ i, 0 ≤ g i)
    (hB : ∀ i, g i ≤ B)
    (hW : ∀ k : Site, ∀ F : Finset Site, ∑ j ∈ F, siteKernel k j ≤ W) (k : Site) :
    Summable (fun j => siteKernel k j * g j) := by
  have hb := (hg k).trans (hB k)
  apply summable_of_sum_le (c := W*B) (fun j => mul_nonneg (kernel_pos _ _).le (hg _))
  intro F
  calc
    _ ≤ ∑ j ∈ F, siteKernel k j * B :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (kernel_pos _ _).le
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hW _ _) hb

/-- A single row of the selected shell controls all exterior sources
for a chosen interior site. This is the estimate preceding the local
pressure inequality in Section 7. -/
theorem exterior_budget {f g : Site → ℝ} {R W ε b C B : ℝ}
    (hc : 0 ≤ C) (hb : 0 ≤ b) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (hB : ∀ j, g j ≤ B) (hfg : ∀ j, f j ≤ C * (b + g j))
    (hW : ∀ k : Site, ∀ F : Finset Site, ∑ j ∈ F, siteKernel k j ≤ W)
    (hs : ∀ l : Site, |‖point l‖-R| ≤ 10 → pressureSum g l ≤ ε)
    {k : Site} (hk : ‖point k‖ ≤ R) (F : Finset Site) :
    ∑ j ∈ F, (if R < ‖point j‖ then siteKernel k j * f j else 0)
      ≤ 16*C * (W*b + ε) := by
  obtain ⟨l,hl,hd⟩ := radial_comparison hk
  have hsum : ∑ j ∈ F, siteKernel l j * g j ≤ ε :=
    (Summable.sum_le_tsum F (fun j _ => mul_nonneg (kernel_pos l j).le (hg j))
      (kernel_sum hg hB hW l)).trans (hs l (by linarith))
  calc
    _ ≤ ∑ j ∈ F, 16*C * (siteKernel l j * b + siteKernel l j * g j) := by
      apply Finset.sum_le_sum
      intro j _
      have hp := kernel_pos l j
      have h := hg j
      split_ifs with he
      · have hh := mul_le_mul (hd j he) (hfg j) (hf j) (by positivity)
        linarith only [hh]
      · positivity
    _ = 16*C * ((∑ j ∈ F, siteKernel l j) * b + ∑ j ∈ F, siteKernel l j * g j) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_mul]
    _ ≤ _ := by gcongr; exact hW _ _

/-- Adding interior sources bounded by C E gives a full, convergent row,
with no loss in the radius of the shell. -/
theorem full_budget {f g : Site → ℝ} {R W ε b C B E : ℝ}
    (hc : 0 ≤ C) (hb : 0 ≤ b) (he : 0 ≤ E)
    (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (hB : ∀ j, g j ≤ B) (hfg : ∀ j, f j ≤ C * (b + g j))
    (hi : ∀ j, ‖point j‖ ≤ R → f j ≤ C*E)
    (hW : ∀ k : Site, ∀ F : Finset Site, ∑ j ∈ F, siteKernel k j ≤ W)
    (hs : ∀ l : Site, |‖point l‖-R| ≤ 10 → pressureSum g l ≤ ε)
    {k : Site} (hk : ‖point k‖ ≤ R) :
    Summable (fun j => siteKernel k j * f j) ∧
    pressureSum f k ≤ W*(C*E) + 16*C*(W*b + ε) := by
  have htot (F : Finset Site) :
      ∑ j ∈ F, siteKernel k j * f j ≤ W*(C*E) + 16*C*(W*b + ε) := by
    calc
      _ ≤ ∑ j ∈ F, (siteKernel k j * (C*E) +
            if R < ‖point j‖ then siteKernel k j * f j else 0) := by
        apply Finset.sum_le_sum
        intro j _
        have h := kernel_pos k j
        split_ifs with h'
        · exact le_add_of_nonneg_left (by positivity)
        · rw [add_zero]; exact mul_le_mul_of_nonneg_left (hi _ (le_of_not_gt h')) h.le
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hW _ _) (by positivity))
          (exterior_budget hc hb hf hg hB hfg hW hs hk F)
  have hnn : 0 ≤ fun j => siteKernel k j * f j := fun j => mul_nonneg (kernel_pos k j).le (hf j)
  exact ⟨summable_of_sum_le hnn htot,Real.tsum_le_of_sum_le hnn htot⟩

end CriticalFlow
