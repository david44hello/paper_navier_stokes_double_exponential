-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.WholeSpace
public import CriticalFlow.CorrectionEnergy

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

def localSource (u : Velocity) (k : Site) (P start t₁ t₂ R : ℝ) : Prop :=
  start + P⁻¹ ≤ t₁ ∧ t₂ ≤ -P⁻¹ ∧ P⁻¹ ≤ t₂-t₁ ∧
  ∀ t ∈ Icc t₁ t₂, (∀ x ∈ ball (0:Space) R,
    ‖u t x‖ + √(gradSq (u t) x) + jet u 2 t x ≤ P) ∧
    P⁻¹ ≤ energy (curl (u t)) (ball (point k) P)

structure EpochAt (u : Velocity) (R μ P s : ℝ) (D : Finset Site) : Prop where
  large : 4 ≤ P
  start : -(3/4) ≤ s
  margin : s ≤ -(1/2) - 1/(4*P)
  count : (D.card : ℝ) ≤ P
  good : ∀ t ∈ Icc s 0, ∀ x ∈ ball (0:Space) R, Regular.Clear D x →
    ‖u t x‖ ≤ μ ∧ √(gradSq (u t) x) + jet u 2 t x ≤ P
  source : ∀ k ∈ D, ‖point k‖ < R → ∃ t₁ t₂, localSource u k P s t₁ t₂ R

def LocalEpoch : Prop :=
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ P L : ℝ → ℝ, PolynomialBound P ∧ PolynomialBound L ∧
      ∀ A : ℝ, 2 ≤ A → 4 ≤ P A ∧ 100 ≤ L A ∧
      ∀ R : ℝ, L A ≤ R → ∀ (U : Velocity) (p : Pressure) (Ω : Set Space) (I : Set ℝ),
      IsOpen Ω → IsOpen I → closedBall 0 (2*R) ⊆ Ω → Icc (-1:ℝ) 0 ⊆ I →
      Solution U p Ω I → critical U (ball 0 (2*R)) (Icc (-1) 0) A →
        ∃ s D, EpochAt U (R/4) μ (P A) s D

/-- A large speed puts a marked site near the center. -/
theorem center_site {u R μ P s D} (e : EpochAt u R μ P s D) (hr : 0 < R)
    (hh : μ < ‖u 0 0‖) : ∃ k ∈ D, ‖point k‖ ≤ 12 := by
  have hp : 0 < P := by linarith [e.large]
  have hs : s ≤ 0 := by linarith [e.margin,show 0 < 1/(4*P) by positivity]
  by_contra! hfar
  refine hh.not_ge (e.good 0 ⟨hs,le_rfl⟩ 0 (mem_ball_self hr) ?_).1
  intro k hk y hy
  have ht := dist_triangle (0 : Space) y (point k)
  rw [dist_zero_left] at ht
  linarith [cube_radius hy,hfar _ hk]

def target (k : Site) (P : ℝ) := base k + (40*P) • direction 0
def largeBall (k : Site) (P : ℝ) := 100*(2+P+dist (target k P) (point k))+1

/-- The walk, the closed test ball of the transfer and the entire box
with its buffer all fit under one polynomial size requirement. -/
theorem place {u R μ P s D} {a : ℝ} (e : EpochAt u R μ P s D) (ha : 1 ≤ a)
    (hr : radius P a ≤ R) (hh : μ < ‖u 0 0‖) :
    ∃ k ∈ D, clearBox D k a ∧
      closedBall (target k P) (largeBall k P) ⊆ ball 0 R ∧
      (∀ z ∈ closure (box a), ∀ y : Space, dist y (shifted (point k) z) ≤ 1 →
        y ∈ annulus 0 1 (radius P a)) ∧
      ∃ t₁ t₂, localSource u k P s t₁ t₂ R := by
  classical
  have hp := e.large
  have hpa : P ≤ P*a^2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
  unfold radius at hr
  obtain ⟨k₀,hk₀,ho⟩ := center_site e (by linarith) hh
  have hc : ((D.image point).card : ℝ) ≤ P :=
    (Nat.cast_le.mpr Finset.card_image_le).trans e.count
  obtain ⟨x,hx,hn,hclear,hann⟩ := regular_box (D.image point) ha
    (by linarith) hc (Finset.mem_image_of_mem point hk₀) ho
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  refine ⟨k,hk,?_,?_,hann,e.source k hk (by linarith)⟩
  · intro z hz l hl y hy
    by_contra! hlt
    apply hclear
    refine ⟨point l,Finset.mem_image_of_mem point hl,z,box_subset_envelope a hz,?_⟩
    linarith [dist_triangle (shifted (point k) z) y (point l),cube_radius hy]
  · intro y hy
    have hdist : dist (target k P) (point k) = 40+40*P :=
      transfer_distance k (by positivity)
    have h₁ := dist_triangle y (target k P) (point k)
    have h₂ := dist_triangle y (point k) 0
    rw [dist_zero_right,dist_zero_right] at h₂
    rw [mem_closedBall,largeBall] at hy
    rw [mem_ball,dist_zero_right]
    linarith

end Inside
end CriticalFlow
