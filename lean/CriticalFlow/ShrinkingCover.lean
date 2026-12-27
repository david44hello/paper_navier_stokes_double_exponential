-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- Every finite subset of the singular set is bounded by the lower limit
of a scale-dependent covering budget, including an infinite lower limit. -/
theorem card_le_lower_limit {X : Type} [MetricSpace X] {S : Set X}
    {H : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hH : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ H r)
    (hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ z : Finset X, (z.card : ℝ) ≤ C * H r ∧
      ∀ x ∈ S, ∃ y ∈ z, dist x y < C * (1 + (H r) ^ (5 / 3 : ℝ)) * r)
    (F : Finset X) (hF : ↑F ⊆ S) :
    (F.card : ℝ≥0∞) ≤ ENNReal.ofReal C * liminf (fun r => ENNReal.ofReal (H r)) (𝓝[>] (0 : ℝ)) := by
  classical
  let B := (F.card : ℝ) / C
  let D := C * (1 + B ^ (5/3 : ℝ))
  have ht : Tendsto (fun r => D*r + D*r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (tendsto_id (α := ℝ) (x := 𝓝 (0 : ℝ)))).const_mul D
    simpa using h.add h
  have sep : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ F, ∀ y ∈ F,
      x ≠ y → D*r + D*r < dist x y := by
    refine (eventually_all_finset F).mpr fun x _ => (eventually_all_finset F).mpr fun y _ => ?_
    by_cases h : x = y
    · simp [h]
    filter_upwards [ht.eventually (gt_mem_nhds (dist_pos.mpr h))] with r hr
    exact fun _ => hr
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal B ≤ ENNReal.ofReal (H r) := by
    filter_upwards [hH,hc,sep,self_mem_nhdsWithin] with r hpos hcov hs hr
    apply ENNReal.ofReal_le_ofReal
    by_contra! hlow
    obtain ⟨z,hz,hcover⟩ := hcov
    have hb : C * (1 + (H r) ^ (5 / 3 : ℝ))*r ≤ D*r := by
      have hr' : 0 < r := hr
      unfold D
      gcongr
    have hselect : ∀ x ∈ F, ∃ y ∈ z, dist x y < D*r := by
      intro x hx
      obtain ⟨y,hy,h⟩ := hcover x (hF hx)
      exact ⟨y,hy,h.trans_le hb⟩
    choose! f hf hd using hselect
    have hinj : Set.InjOn f (↑F : Set X) := by
      intro x hx y hy heq
      by_contra hne
      have hy' := hd y hy
      rw [← heq,dist_comm] at hy'
      linarith [hd x hx,hs x hx y hy hne,dist_triangle x (f x) y]
    have hcard : F.card ≤ z.card := Finset.card_le_card_of_injOn f hf hinj
    have hcast : (F.card : ℝ) ≤ z.card := by exact_mod_cast hcard
    apply hlow.not_ge
    exact (div_le_iff₀ hC).mpr (by linarith)
  have hbound := le_liminf_of_le (f := 𝓝[>] (0 : ℝ)) (by isBoundedDefault) he
  have hB : ENNReal.ofReal C * ENNReal.ofReal B = F.card := by
    rw [← ENNReal.ofReal_mul hC.le, show C*B = F.card by unfold B; field_simp,
      ENNReal.ofReal_natCast]
  exact hB.ge.trans (mul_le_mul_right hbound _)

end CriticalFlow
