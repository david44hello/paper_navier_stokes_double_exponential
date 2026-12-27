-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Theorem
public import CriticalFlow.GradientCount

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open Real

/-- The last sentence of Proposition 2.1. The new polynomial comes from
the cubic bound divided by the fixed truncation threshold. -/
theorem initial_cubic_epoch (G : Regular.GlobalInputs) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ P : ℝ → ℝ, PolynomialBound P ∧ ∀ M : ℝ, 2 ≤ M →
    ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Icc (-1) 0) →
    critical u univ {(-1:ℝ)} M → ∃ s D, epoch u (Icc (-1) 0) μ (P M) s D := by
  obtain ⟨μ₀,hμ₀,H⟩ := Regular.global_epoch G
  refine ⟨μ₀,hμ₀,?_⟩
  intro μ hμ hμ'
  obtain ⟨a,a₀,C,ha,_,hc,h⟩ := H μ hμ hμ'
  let L := fun M : ℝ => 2 + (1/a)*M^3
  have hl : PolynomialBound L := (PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 2)).add
    ((PolynomialBound.constant (by positivity : 0 ≤ 1/a)).mul (PolynomialBound.id_bound.pow 3))
  refine ⟨fun M => C*(L M)^C,(PolynomialBound.constant hc.le).mul (hl.rpow hc.le),?_⟩
  intro M hM u p sol hu
  have hpos : 0 < M := by linarith
  have ht : -1 ∈ Icc (-1:ℝ) 0 := by norm_num
  obtain ⟨hi,hb⟩ := hu _ (mem_singleton _)
  rw [integrableOn_univ] at hi
  have hm : 2 ≤ L M := le_add_of_nonneg_right (by positivity)
  refine h _ hm u p _ sol (Or.inl ⟨rfl,Or.inl ?_⟩)
  refine (tail_of_cube ha (sol.smooth_at ht).continuous.measurable hi).trans
    ((div_le_div_of_nonneg_right hb ha.le).trans ?_)
  unfold L
  rw [div_eq_mul_one_div,mul_comm]
  linarith

/-- Extension from open neighborhoods to arbitrary neighborhoods. -/
theorem density_neighborhood {a : ℝ} (d : DensityBound a) {L η : ℝ}
    (hl : 0 ≤ L) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
    ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Ico 0 T) →
    ∀ x ∈ singularSet u T, ∀ r₀ : ℝ, 0 < r₀ → r₀ < Real.sqrt T →
    lowerDensity (tail u T a) r₀ L η → ∀ B ∈ 𝓝 x,
    ∀ᶠ t in 𝓝[<] T, c * log ((T-t)⁻¹) ≤ cubeMass (u t) B := by
  obtain ⟨c,hc,H⟩ := d _ _ hl hη
  refine ⟨c,hc,?_⟩
  intro T ht u p hu x hx r hr hr' hd B hB
  obtain ⟨O,hO,ho,hx'⟩ := _root_.mem_nhds_iff.mp hB
  filter_upwards [H T ht u p hu x hx r hr hr' hd O ho hx',Ioo_mem_nhdsLT ht] with t he ht'
  exact he.trans (setIntegral_mono_set (hu.integrable_cube (Ioo_subset_Ico_self ht')).integrableOn
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hO))

private lemma exact_volume {K r : ℝ} (hk : 0 < K) (hr : 0 < r) :
    let V := Regular.ballVolume
    let L := 2*(1+V)
    let D := L*r*K^(3/2:ℝ)*exp (K/2)
    ((K*r)^3*V) * (D⁻¹)^2 ≤ (r*exp (-K))/2 := by
  intro V L D
  have hv : 0 < V := Regular.ballVolume_pos
  have hl : 0 < L := by unfold L; positivity
  have he₁ : (K^(3/2:ℝ))^2 = K^3 := by
    rw [← rpow_natCast _ 2,← rpow_mul hk.le]; norm_num
  have he₂ : exp (K/2)^2 = exp K := by rw [sq,← exp_add,add_halves]
  have h : 2*V ≤ L^2 := by unfold L; nlinarith
  unfold D
  rw [inv_pow,mul_pow _ (exp _),mul_pow _ (K^_),he₁,he₂,exp_neg]
  field_simp
  linarith

/-- Cubic mass estimate with the precise polynomial factor of Section 5. -/
theorem sharp_mass {K r : ℝ} (hk : 0 < K) (hr : 0 < r)
    (v : Space → Space) (x : Space) (hi : Integrable (fun y => ‖v y‖^3))
    (he : r*exp (-K) ≤ energy v (annulus x r (K*r))) :
    1 ≤ 4*(1+Regular.ballVolume)*K^(3/2:ℝ)*exp (3*K/2)*cubeMass v (annulus x r (K*r)) := by
  let S := annulus x r (K*r)
  let V := Regular.ballVolume
  let L := 2*(1+V)
  let D := L*r*K^(3/2:ℝ)*exp (K/2)
  have hv : 0 < V := Regular.ballVolume_pos
  have hl : 0 < L := by unfold L; positivity
  have hd : 0 < D := by unfold D; positivity
  have hsub : S ⊆ ball x (K*r) := fun _ hy => hy.2
  have hf : volume S ≠ ⊤ := ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have hm : volume.real S ≤ (K*r)^3*V := by
    refine (measureReal_mono hsub measure_ball_lt_top.ne).trans_eq ?_
    rw [Short.volume_real_ball _ (by positivity)]
    unfold V Regular.ballVolume
    ring
  have h₂ : IntegrableOn (fun y => ‖v y‖^2) S := by
    by_contra bad
    change r*exp (-K) ≤ ∫ y in S, ‖v y‖^2 at he
    rw [integral_undef bad] at he
    exact he.not_gt (by positivity)
  have hc : IntegrableOn (fun _ : Space => (D⁻¹)^2) S := integrableOn_const hf
  have h₃ : r*exp (-K) ≤ (r*exp (-K))/2 + D*cubeMass v S := by
    refine he.trans ?_
    calc
      _ ≤ ∫ y in S, ((D⁻¹)^2 + D*‖v y‖^3) := by
        apply integral_mono h₂ (hc.add (hi.integrableOn.const_mul D))
        intro y
        rcases le_total ‖v y‖ D⁻¹ with ha|ha
        · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (norm_nonneg _) ha 2) (by positivity)
        · have ht := (inv_le_iff_one_le_mul₀ hd).mp ha
          exact le_add_of_nonneg_of_le (sq_nonneg _) ((le_mul_of_one_le_left (sq_nonneg _) ht).trans_eq
            (by ring))
      _ = volume.real S * (D⁻¹)^2 + D*cubeMass v S := by
        rw [integral_add hc (hi.integrableOn.const_mul D),setIntegral_const,smul_eq_mul,integral_const_mul]
        rfl
      _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans
        (exact_volume hk hr)) le_rfl
  have hb : r*exp (-K) ≤ 2*D*cubeMass v S := by linarith
  have hh := (one_le_div (by positivity : 0 < r*exp (-K))).mpr hb
  change 1 ≤ 4*(1+Regular.ballVolume)*K^(3/2:ℝ)*exp (3*K/2)*cubeMass v S
  exact hh.trans_eq (by
    unfold D L V
    rw [exp_neg,show 3*K/2 = K/2 + K by ring,exp_add]
    field_simp
    ring)

/-- The finite-family bound after Theorem 5.1. Each rescaled field
has the same initial tail bound and the physical annuli are disjoint. -/
theorem finite_scales (G : Regular.GlobalInputs) :
    ∃ a μ d C : ℝ, 0 < a ∧ 0 < μ ∧ 0 < d ∧ 0 < C ∧
    ∀ M : ℝ, 2 ≤ M → ∀ (u : Velocity) (p : Pressure) (x : Space) (t : ℝ),
    Integrable (fun y => ‖u t y‖^3) → ∀ F : Finset ℝ,
    (∀ r ∈ F, 0 < r ∧ μ < r*‖u t x‖ ∧
      ClassicalFlow (rescale u x t r) (rescalePressure p x t r) (Icc (-1) 0) ∧
      tailEnergy (rescale u x t r (-1)) a ≤ M) →
    let K := M^d
    (F : Set ℝ).PairwiseDisjoint (fun r => annulus x r (K*r)) →
    (F.card : ℝ) ≤ C*K^(3/2:ℝ)*exp (3*K/2)*cubeMass (u t) univ := by
  obtain ⟨a,μ,_,ha,hμ,_,_,⟨d,hd,H⟩,_⟩ := annular_of_epoch (Regular.global_epoch G)
    G.tao G.gaussian G.extension G.cutoffs G.vorticity_law
  have hv := Regular.ballVolume_pos
  let C := 4*(1+Regular.ballVolume)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨a,μ,d,C,ha,hμ,hd,hc,?_⟩
  intro M hM u p x t hi F hF K hdis
  have h₀ : 0 < M := by linarith
  have hk : 0 < K := rpow_pos_of_pos h₀ d
  let D := C*K^(3/2:ℝ)*exp (3*K/2)
  have hd' : 0 < D := by unfold D; positivity
  have hb (r) (hr : r ∈ F) : D⁻¹ ≤ cubeMass (u t) (annulus x r (K*r)) := by
    obtain ⟨hr',hh,hs,he⟩ := hF r hr
    have hh' : μ < ‖rescale u x t r 0 0‖ := by simpa [rescale,norm_dilate _ _ hr'] using hh
    obtain ⟨_,_,_,_,_,hm⟩ := H _ hM _ _ hs he hh'
    change exp (-K) ≤ energy (dilate (u (t+r^2*0)) x r) (annulus 0 1 K) at hm
    rw [mul_zero,add_zero,scaled_annulus _ _ hr',one_mul,le_div_iff₀ hr',mul_comm] at hm
    rw [inv_le_iff_one_le_mul₀ hd',mul_comm]
    exact sharp_mass hk hr' _ _ hi hm
  have h := disjoint_mass (u t) univ hi.integrableOn F (fun r => annulus x r (K*r))
    (fun _ _ => measurable_annulus _ _ _) (fun _ _ => subset_univ _) hdis _ hb
  rw [← div_eq_mul_inv,div_le_iff₀ hd',mul_comm] at h
  exact h

end CriticalFlow
