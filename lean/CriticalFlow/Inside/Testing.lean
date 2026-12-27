-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Inside.Pressure

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Inside

open Real Propagation

open Regular

theorem interpolation_cost {X r D : ℝ} (hr : 0 < r) (hx : 1 ≤ X) (hd : D ≤ X) :
    D*√r*(r/X^4)^(3/2:ℝ) ≤ r^2/X^4 := by
  have hp : 0 < X := by linarith
  have h₁ : (X^4)^(3/2:ℝ) = X^6 := by
    rw [← rpow_natCast X 4, ← rpow_mul hp.le]
    norm_num
  have h₂ : √r*r^(3/2:ℝ) = r^2 := by
    rw [Real.sqrt_eq_rpow, ← rpow_add hr]
    norm_num
  rw [div_rpow hr.le (by positivity),h₁,← mul_div_assoc,mul_assoc,h₂]
  calc
    _ ≤ X*r^2/X^6 := by gcongr
    _ ≤ _ := by field_simp; linarith

def Checked (c : Constants) (C X : ℝ) : Prop :=
  ∀ {U P A R}, ∀ f : Flow c U P A R, A ≤ X → 2*c.B*A ≤ R →
    ∀ y t r l, Scales X r l → GoodWindow R y t r l →
    (localMass U (radiusSet y t r l) ≤ r^2/X^4 ∨
      localMass f.V (radiusSet y t r l) ≤ r^2/X^4) →
    ∀ σ ∈ Ioc (t-(r/2)^2) t, ∀ z ∈ ball y (r/2), ‖U σ z‖ ≤ C/r

theorem tested (c : Constants) (js : JiaSverak21)
    (cz : ∃ D, 0 < D ∧ LocalRiesz c.T D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, Checked c C X := by
  obtain ⟨ε,C,he,hc,H⟩ := criterion js c
  obtain ⟨D,hd,hr⟩ := cz
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (D*shellCoeff),
      eventually_ge_atTop ballVolume,eventually_ge_atTop (2*c.B*(4*Real.pi/3)^(1/6:ℝ)),
      eventually_ge_atTop ε⁻¹] with X hD hk hv hs he'
  intro U P A R f ha hR y t r l h w hm
  have hsmall (σ : ℝ) (ht : σ ∈ Icc (-1:ℝ) 0) (z : Space) (hz : z ∈ ball 0 R) :
      ‖f.b σ z‖ ≤ 1 := by
    refine (f.drift ht hz).trans ?_
    rw [← mul_div_assoc,div_le_one (by linarith [f.data.hR100] : 0 < R)]
    exact hR
  exact local_test hr H f h w hd hD hk ha hv hsmall hs (by
    have h' := inv_anti₀ (inv_pos.mpr he) he'
    simpa using h') hm

def Smoothing (c : Constants) (C X : ℝ) : Prop :=
  ∀ {U P A R}, ∀ f : Flow c U P A R, A ≤ X → 2*c.B*A ≤ R →
    ∀ s ∈ Icc (-7/8:ℝ) 0, dirichlet f s ≤ X^2 →
    ∀ r : ℝ, 0 < r → r ≤ (X^40)⁻¹ → s+r^2 ≤ 0 →
    ∀ y ∈ ball (0:Space) (R/2), ∀ σ ∈ Ioc (s+r^2-(r/2)^2) (s+r^2),
    ∀ z ∈ ball y (r/2), ‖U σ z‖ ≤ C/r

lemma fits {y : Space} {R l : ℝ} (hr : 100 ≤ R) (hy : y ∈ ball 0 (R/2)) (hl : l ≤ 1) :
    closedBall y l ⊆ ball (0:Space) R := by
  intro z hz
  rw [mem_closedBall] at hz
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle z y 0]

theorem derivative_at (int : InteriorEstimate) {C : ℝ} (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {u : Velocity} {p : Pressure} {R r t : ℝ} {y : Space},
    Solution u p (ball 0 R) (Icc (-1) 0) → 0 < r → r ≤ 1 →
    Ioc (t-(r/2)^2) t ⊆ Icc (-1) 0 → ball y (r/2) ⊆ ball 0 R →
    (∀ σ ∈ Ioc (t-(r/2)^2) t, ∀ z ∈ ball y (r/2), ‖u σ z‖ ≤ C/r) →
    ‖u t y‖ + √(gradSq (u t) y) + jet u 2 t y ≤ D/r^3 := by
  obtain ⟨B,hb,h₁⟩ := int C hc 1
  obtain ⟨E,he,h₂⟩ := int C hc 2
  refine ⟨C+4*√3*B+8*E,by positivity,?_⟩
  intro u p R r t y sol hr hr' ht hy hu
  have hs := sol.restrict hy ht
  have h : ∀ σ ∈ Ioc (t-(r/2)^2) t, ∀ z ∈ ball y (r/2), ‖u σ z‖ ≤ C/(r/2) :=
    fun σ hσ z hz => (hu σ hσ z hz).trans
      (div_le_div_of_nonneg_left hc.le (half_pos hr) (half_le_self hr.le))
  have ht' : t ∈ Ioc (t-(r/2/2)^2) t := ⟨sub_lt_self _ (by positivity),le_rfl⟩
  have h₃ := h₁ y t _ (half_pos hr) u p hs h t ht' y (mem_ball_self (by positivity))
  have h₄ := h₂ y t _ (half_pos hr) u p hs h t ht' y (mem_ball_self (by positivity))
  have ht'' : t ∈ Ioc (t-(r/2)^2) t := ⟨sub_lt_self _ (by positivity),le_rfl⟩
  have hb₁ := hu t ht'' y (mem_ball_self (half_pos hr))
  calc
    _ ≤ C/r + √3*(B/(r/2)^2) + E/(r/2)^3 :=
      add_le_add (add_le_add hb₁ ((sqrt_gradSq_le_jet_one u t y).trans
        (mul_le_mul_of_nonneg_left h₃ (by positivity)))) h₄
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_of_le_one_right (show 0 ≤ √3*B by positivity) hr',
        mul_le_of_le_one_right hc.le (pow_le_one₀ hr.le hr' (n := 2))]

end Inside
end CriticalFlow
