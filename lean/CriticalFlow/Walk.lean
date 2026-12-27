-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- A walk that strictly increases one coordinate reaches an unobstructed
site with displacement bounded by the step size times the number of sites. -/
theorem last_site {X : Type} [MetricSpace X] (F : Finset X) (coord : X → ℝ)
    (blocked : X → Prop) {step : ℝ} (hstep : 0 ≤ step)
    (advance : ∀ x ∈ F, blocked x → ∃ y ∈ F,
       coord x < coord y ∧ dist x y ≤ step) {x : X} (hx : x ∈ F) :
    ∃ y ∈ F, ¬ blocked y ∧ coord x ≤ coord y ∧ dist x y ≤ F.card * step := by
  classical
  let after (z : X) := F.filter fun y => coord z < coord y
  have aux (n : ℕ) : ∀ z ∈ F, (after z).card ≤ n →
      ∃ y ∈ F, ¬ blocked y ∧ coord z ≤ coord y ∧ dist z y ≤ (n:ℝ) * step := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hz hcard
      by_cases hb : blocked z
      · obtain ⟨w,hw,hl,hd⟩ := advance z hz hb
        have hs : after w ⊂ after z := by
          constructor
          · intro y hy
            obtain ⟨hy1,hy2⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨hy1,hl.trans hy2⟩
          · intro h
            have : w ∈ after w := h (Finset.mem_filter.mpr ⟨hw,hl⟩)
            exact lt_irrefl _ (Finset.mem_filter.mp this).2
        have hc := lt_of_lt_of_le (Finset.card_lt_card hs) hcard
        obtain ⟨y,hy,hb',hy',hd'⟩ := ih _ hc w hw le_rfl
        refine ⟨y,hy,hb',hl.le.trans hy',?_⟩
        have hk : ((after w).card:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hc
        linarith [dist_triangle z w y,mul_le_mul_of_nonneg_right hk hstep]
      · exact ⟨z,hz,hb,le_rfl,by rw [dist_self]; positivity⟩
  exact aux F.card x hx (Finset.card_filter_le _ _)

end CriticalFlow
