-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Geometry

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- If the speed at the origin exceeds the cutoff, the good-region estimate
forces an exceptional cube near the origin. -/
theorem origin_site {u : Velocity} {J : Set ℝ} {μ P s : ℝ} {D : Finset Site}
    (he : epoch u J μ P s D) (h0 : 0 ∈ J) (hh : μ < ‖u 0 0‖) :
    ∃ k ∈ D, ‖point k‖ ≤ 12 := by
  obtain ⟨hp,_,hs,_,h,_⟩ := he
  by_contra! hfar
  have hp' : 0 < P := by linarith
  apply hh.not_ge
  refine (h 0 h0 (by linarith [show 0 < 1/(4*P) by positivity]) 0 ?_).1
  intro k hk y hy
  have ht := dist_triangle (0 : Space) y (point k)
  rw [dist_zero_left] at ht
  linarith [cube_radius hy,hfar _ hk]

def clearBox (D : Finset Site) (k : Site) (α : ℝ) : Prop :=
  ∀ z ∈ closure (box α), ∀ l ∈ D, ∀ y ∈ unitCube l,
    20 ≤ dist (shifted (point k) z) y

theorem epoch_box {u : Velocity} {J : Set ℝ} {μ P s α : ℝ} {D : Finset Site}
    (he : epoch u J μ P s D) (ha : 1 ≤ α)
    (hsite : ∃ k ∈ D, ‖point k‖ ≤ 12) :
    ∃ k ∈ D, ‖point k‖ ≤ 100000*P*α^2 ∧ clearBox D k α ∧
      (∀ z ∈ closure (box α), ∀ y : Space, dist y (shifted (point k) z) ≤ 1 →
        y ∈ annulus 0 1 (200000*P*α^2)) ∧
      ∃ t₁ t₂, sourceInterval u k P s t₁ t₂ := by
  classical
  obtain ⟨k₀,hk₀,ho⟩ := hsite
  have hc : ((D.image point).card : ℝ) ≤ P :=
    (Nat.cast_le.mpr Finset.card_image_le).trans he.2.2.2.1
  obtain ⟨x,hx,hn,hclear,hann⟩ := regular_box (D.image point) ha
    (by linarith [he.1]) hc (Finset.mem_image_of_mem point hk₀) ho
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  refine ⟨k,hk,hn,?_,hann,he.2.2.2.2.2 k hk⟩
  intro z hz l hl y hy
  by_contra! hlt
  apply hclear
  refine ⟨point l,Finset.mem_image_of_mem point hl,z,box_subset_envelope α hz,?_⟩
  linarith [dist_triangle (shifted (point k) z) y (point l),cube_radius hy]

/-- The target lies at fixed distance from the chosen center independently
of how far the far face is placed. -/
theorem transfer_distance (k : Site) {d : ℝ} (hd : 0 ≤ d) :
    dist (shifted (point k) (d • direction 0)) (point k) = 40+d := by
  have hn : ‖direction 0‖ = 1 := by simp [direction,EuclideanSpace.single]
  unfold shifted
  rw [add_assoc, ← add_smul, dist_eq_norm, add_sub_cancel_left,
    norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

end CriticalFlow
