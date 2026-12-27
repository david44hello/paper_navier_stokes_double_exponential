-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Radii

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

/-- Convert the estimate on a half-cylinder into the two derivative
bounds at its top center. -/
theorem derivative_cost (int : InteriorEstimate) {C : ℝ} (hc : 0 < C) :
    ∃ F : ℝ → ℝ, (∀ X, PolynomialBound X → PolynomialBound (fun M => F (X M))) ∧
    ∀ {u p Ω J}, Solution u p Ω J → ∀ {x : Space} {t X α : ℝ}, 4 ≤ X →
      ball x (testRadius X/2) ⊆ Ω →
      Ioc (t-(testRadius X/2)^2) t ⊆ J →
      RegularCylinder u x t (testRadius X) C α →
      √(gradSq (u t) x) + jet u 2 t x ≤ F X := by
  obtain ⟨B,hb,h₁⟩ := int C hc 1
  obtain ⟨D,hd,h₂⟩ := int C hc 2
  refine ⟨fun X => √3*(B*(2*X^16)^2) + D*(2*X^16)^3,?_,?_⟩
  · intro X hx
    have h := (PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 2)).mul (hx.pow 16)
    exact ((PolynomialBound.constant (by positivity : 0 ≤ √3)).mul
      ((PolynomialBound.constant hb.le).mul (h.pow 2))).add
        ((PolynomialBound.constant hd.le).mul (h.pow 3))
  intro u p Ω J hu x t X α hx hΩ hJ hr
  let r := testRadius X
  have hpos : 0 < r := (radius_bounds hx).1
  have hpos' := half_pos hpos
  have hbound : ∀ s ∈ Ioc (t-(r/2)^2) t, ∀ y ∈ ball x (r/2), ‖u s y‖ ≤ C/(r/2) :=
    fun s hs y hy => (hr.1 s hs y hy).trans
      (div_le_div_of_nonneg_left hc.le hpos' (half_le_self hpos.le))
  have ht : t ∈ Ioc (t-(r/2/2)^2) t := ⟨sub_lt_self _ (by positivity),le_rfl⟩
  have hsol := hu.restrict hΩ hJ
  have h₃ := h₁ x t (r/2) hpos' u p hsol hbound t ht x (mem_ball_self (by positivity))
  have h₄ := h₂ x t (r/2) hpos' u p hsol hbound t ht x (mem_ball_self (by positivity))
  have he : (r/2)⁻¹ = 2*X^16 := by simp [r,testRadius]
  rw [div_eq_mul_inv,← inv_pow,he] at h₃ h₄
  exact add_le_add ((sqrt_gradSq_le_jet_one u t x).trans
    (mul_le_mul_of_nonneg_left h₃ (by positivity))) h₄

structure GoodPointData (ε C α D W b X : ℝ) : Prop where
  regular : Regularity ε C α
  riesz : RieszLocalization D
  rows : Counting.RowBound W
  row_pos : 0 < W
  power_pos : 0 < α
  power_le : α ≤ 1
  d_pos : 1 ≤ D
  d_le : D ≤ X
  x_min : 4 ≤ X
  b_pos : 0 < b
  b_le : b ≤ X
  oscillation : 4*C ≤ b*X
  mass : massCost D W ≤ ε*X
  cost : 625*W*8 < (b/2)^3*ballVolume*X

theorem good_point {ε C α D W b X : ℝ} (a : GoodPointData ε C α D W b X)
    {u v p J a₀ M} (dec : Decomposition u v p J a₀ M) (ha : a₀ ≤ 1)
    (hm : 2 ≤ M) (hm' : M ≤ X) {s : ℝ} (hs : -(3/4) ≤ s) (hs' : s ≤ -(9/16))
    (hbudget : CubeBudget u s b (markScale X α))
    (early : ∀ σ ∈ Icc (s-testRadius X^2) (s+testRadius X^2), ∀ y, ‖u σ y‖ ≤ X)
    {A : Finset Site} (marks : Marked u s b (markScale X α) A)
    {x : Space} (clear : Clear A x) :
    ∀ t ∈ J, s ≤ t → ‖u t x‖ ≤ 2*b ∧ RegularCylinder u x t (testRadius X) C α := by
  obtain ⟨hr,hl,hl',hr',_⟩ := radius_bounds a.x_min
  obtain ⟨_,hd,hd',_,hn⟩ := zoom_bounds a.x_min a.power_pos a.power_le
  have hn' := (hm.trans hm').trans hn
  obtain ⟨h₁,h₂⟩ := scale_cost a.x_min a.power_pos a.power_le a.b_pos a.oscillation a.cost
  have hreg (t : ℝ) (ht : t ∈ J) (hst : s ≤ t) : RegularCylinder u x t (testRadius X) C α := by
    have htime : Icc (t-testRadius X^2) t ⊆ Ioc (-1:ℝ) 0 ∩ J := by
      intro y hy
      have hy' : -1 < y := by nlinarith [hy.1]
      have hy₀ := hy.2.trans (dec.time_le ht)
      refine ⟨⟨hy',hy₀⟩,?_⟩
      rcases eq_or_lt_of_le hy.2 with e|e
      · rwa [e]
      exact dec.on_open ⟨hy',e.trans_le (dec.time_le ht)⟩
    have hl₀ : 0 < nearRadius X := by linarith
    have hh := near_mass (r := testRadius X) a.rows hn' a.b_le (lt_of_lt_of_le (by norm_num) a.x_min)
      hbudget marks clear hl₀ hl' (dec.time_le ht) hst
      (dec.flow.velocity.continuousOn.mono
        (prod_mono (show Icc (t-testRadius X^2) t ⊆ J from fun _ hz => (htime hz).2) (subset_univ _)))
      early
    exact pressure_test a.riesz a.d_pos a.regular dec ha hr hl hl' htime
      (far_radius a.x_min a.d_pos a.d_le hm hm') hh
      (scale_mass a.x_min a.power_pos a.power_le a.d_pos a.row_pos a.mass)
  intro t ht hst
  exact ⟨persist_speed a.rows hn' hbudget marks clear a.b_pos hs' hr (by linarith) hd hd'
    h₁ h₂ dec.on_open (by linarith) hreg t ht (dec.time_le ht) hst, hreg t ht hst⟩

end Regular
end CriticalFlow
