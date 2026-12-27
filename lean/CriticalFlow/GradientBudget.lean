-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.GradientSix

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open Real

namespace Counting

open scoped Classical

/-- A radius fixed independently of the approaching time. -/
lemma disjoint_radius (F : Finset Space) :
    ∃ R : ℝ, 0 < R ∧ (↑F : Set Space).PairwiseDisjoint (fun y => ball y R) := by
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ F, ∀ y ∈ F, x ≠ y → r+r < dist x y := by
    refine (eventually_all_finset F).mpr fun x _ =>
      (eventually_all_finset F).mpr fun y _ => ?_
    by_cases he : x = y
    · simp [he]
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr he))] with r hr
    exact fun _ => by linarith [hr.2]
  obtain ⟨r,hr,hr'⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨r,hr',?_⟩
  intro x hx y hy hne
  exact disjoint_left.mpr fun {z} hzx hzy => by
    have hx' := mem_ball.mp hzx
    have hy' := mem_ball.mp hzy
    rw [dist_comm] at hx'
    linarith [hr x hx y hy hne,dist_triangle x z y]

theorem sum_disjoint {F : Finset Space} {R : ℝ}
    (hd : (↑F : Set Space).PairwiseDisjoint (fun y => ball y R))
    {d : Space → ℝ} (hn : ∀ z, 0 ≤ d z) (hi : Integrable d volume) :
    (∑ z ∈ F, ∫ y in ball z R, d y) ≤ ∫ y in univ, d y := by
  rw [← integral_biUnion_finset F (s := fun y => ball y R) (fun _ _ => measurableSet_ball)
    hd (fun _ _ => hi.integrableOn)]
  exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn)
    (Eventually.of_forall (subset_univ _))

/-- A bounded scaled gradient gives a bounded normalized energy tail. -/
theorem grad_tail {r a S B : ℝ} (hr : 0 < r) (ha : 0 < a) (hs : 0 < S)
    {u : Velocity} {T : ℝ} (v : Space → Space) (hv : v = u (T-r^2))
    (hcont : Continuous v) (hi : Integrable (fun y => ‖v y‖^6) volume)
    (h₂ : Integrable (fun y => ‖v y‖^2) volume)
    (h₆ : sixthMass v univ ≤ (S*gradientMass v univ)^3)
    (hB : r * gradientMass v univ ≤ B) :
    tail u T a r ≤ (2/a)^4 * (S*B)^3 := by
  have he := (tail_six hcont hi h₂ (by positivity : 0 < a/(2*r))).trans h₆
  have hg := gradient_nn v univ
  unfold tail
  rw [← hv]
  calc
    _ = (2/a)^4 * r^3 * ((a/(2*r))^4 * tailEnergy v (a/(2*r))) := by field_simp
    _ ≤ (2/a)^4 * r^3 * (S*gradientMass v univ)^3 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (2/a)^4 * (S*(r*gradientMass v univ))^3 := by ring
    _ ≤ _ := by gcongr

/-- Summing the local Sobolev inequalities over disjoint fixed balls
eliminates dependence on the size of the selected finite subset. -/
theorem finite_grad_budget {v : Space → Space} (hv : Continuous v)
    (hi : Integrable (fun y => ‖v y‖^6) volume)
    (h₂ : Integrable (fun y => ‖v y‖^2) volume)
    (hg : Integrable (gradSq v) volume)
    {F : Finset Space} {R S c r : ℝ} (hs : 0 < S) (hr : 0 < r)
    (hd : (↑F : Set Space).PairwiseDisjoint (fun y => ball y R))
    (hsob : ∀ x : Space, sixthMass v (ball x R)^(1/3:ℝ) ≤
        S*(gradientMass v (ball x R) + (R^2)⁻¹*energy v (ball x R)))
    (hc : ∀ x ∈ F, ∃ y : Space, ball y (2*r) ⊆ ball x R ∧
        c*r ≤ energy v (ball y (2*r))) :
    (F.card : ℝ) * c ≤ volCost*S*(r*gradientMass v univ + r*(R^2)⁻¹*energy v univ) := by
  have hvc := volCost_pos
  have hsite (x : Space) (hx : x ∈ F) :
      c ≤ volCost*S*(r*gradientMass v (ball x R) + r*(R^2)⁻¹*energy v (ball x R)) := by
    obtain ⟨y,hy,h⟩ := hc x hx
    apply le_of_mul_le_mul_right _ hr
    calc
      _ ≤ _ := h.trans (local_six hv hi hr hy)
      _ ≤ volCost*r^2 * (S*(gradientMass v (ball x R) + (R^2)⁻¹ * energy v (ball x R))) :=
        mul_le_mul_of_nonneg_left (hsob x) (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ _x ∈ F, c := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ F, volCost*S*(r*gradientMass v (ball x R) + r*(R^2)⁻¹*energy v (ball x R)) :=
      Finset.sum_le_sum hsite
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (sum_disjoint hd (grad_nn v) hg) hr.le)
        (mul_le_mul_of_nonneg_left (sum_disjoint hd (fun _ => sq_nonneg _) h₂) (by positivity)))
        (by positivity)

end Counting
end CriticalFlow
