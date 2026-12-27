-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.GradientBudget

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Counting

lemma small_scale {A B c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), A*r < R ∧ B*r < c := by
  have ht (D : ℝ) : Tendsto (fun r => D*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (tendsto_id (α := ℝ) (x := 𝓝 (0:ℝ)))).const_mul D
  exact ((ht A).eventually (gt_mem_nhds hR)).and ((ht B).eventually (gt_mem_nhds hc))

private lemma fit {r R D H L : ℝ} {x y : Space} (hr : 0 < r) (hd : 0 < D)
    (hh : 0 ≤ H) (hb : H ≤ L) (h : (D*(1+L^(5/3:ℝ))+2)*r < R)
    (hxy : dist x y ≤ D*(1+H^(5/3:ℝ))*r) :
    ball y (2*r) ⊆ ball x R := by
  have hm : D*(1+H^(5/3:ℝ))*r ≤ D*(1+L^(5/3:ℝ))*r := by gcongr
  intro z hz
  rw [mem_ball] at hz ⊢
  rw [dist_comm] at hxy
  linarith [dist_triangle z y x]

private lemma get_card {n c A r G e : ℝ} (hc : 0 < c) (hn : 1 ≤ n)
    (he : A*e < c/2) (h : n*c ≤ A*(r*G+e)) :
    n ≤ (2*A/c)*(r*G) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_right hn hc.le]

/-- The gradient estimate following Proposition 7.1. A finite set F
needs no sequence choice. When r times the Dirichlet integral is large,
the inequality is automatic. Otherwise a uniform tail bound forces all
charging balls into disjoint fixed neighborhoods. -/
theorem gradient_count (sob : SobolevSix) (en : EnergyInequality)
    {a : ℝ} (ha : 0 < a) (charge : Charge a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (p : Pressure),
      ClassicalFlow u p (Ico 0 T) → ∀ F : Finset Space, ↑F ⊆ singularSet u T →
        (F.card : ℝ≥0∞) ≤ ENNReal.ofReal C *
          liminf (fun r => ENNReal.ofReal (gradScale u T r)) (𝓝[>] 0) := by
  obtain ⟨S,hs,hS⟩ := sob
  obtain ⟨c,D,hc,hd,H⟩ := charge
  let A := volCost*S
  have hA : 0 < A := mul_pos volCost_pos hs
  let C := 1+2*A/c
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro T ht u p hu F hf
  rcases F.eq_empty_or_nonempty with he|he
  · simp [he]
  have hn : 1 ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr he
  obtain ⟨R,hR,hdisj⟩ := disjoint_radius F
  let B := (2/a)^4 * (S*(F.card:ℝ))^3
  let L := D*(1+B^(5/3:ℝ))+2
  let E := energy (u 0) univ
  have hh := small_scale (A := L) (B := A*(R^2)⁻¹*E) (half_pos hc) hR
  have eve : ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal ((F.card:ℝ)/C) ≤
      ENNReal.ofReal (gradScale u T r) := by
    filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr ht),hh] with r hr hr'
    have hr0 := hr.1
    have ht' : T-r^2 ∈ Ico 0 T := by
      constructor <;> nlinarith [hr.2,sq_sqrt ht.le]
    let v := u (T-r^2)
    have hv := hu.smooth_at ht'
    have h₂ : Integrable (fun z => ‖v z‖^2) volume := (hu.l2_at ht').norm.integrable_sq
    have hg := gradient_integrable hu ht'
    have hG : 0 ≤ r*gradientMass v univ := mul_nonneg hr0.le (gradient_nn _ _)
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hC,mul_comm]
    change _ ≤ C * (r * gradientMass v univ)
    rcases le_total (F.card:ℝ) (r * gradientMass v univ) with hbig|hlow
    · exact hbig.trans (le_mul_of_one_le_left hG (le_add_of_nonneg_right (by positivity)))
    obtain ⟨hi,h₆,hball⟩ := hS v hv (hu.l2_at ht') hg
    have htail : tail u T a r ≤ B := grad_tail hr0 ha hs v rfl hv.continuous hi h₂ h₆ hlow
    have hsite (x : Space) (hx : x ∈ F) : ∃ y : Space,
        ball y (2*r) ⊆ ball x R ∧ c*r ≤ energy v (ball y (2*r)) := by
      obtain ⟨y,hxy,hcharge⟩ := H T ht u p hu r hr x (hf hx)
      exact ⟨y,fit hr0 hd (tail_nonneg _ _ _ hr0.le) htail hr'.1 hxy,
        hcharge.trans (setIntegral_mono_set h₂.integrableOn (Eventually.of_forall fun _ =>
          sq_nonneg _) (Eventually.of_forall inter_subset_left))⟩
    have hsum := finite_grad_budget hv.continuous hi h₂ hg hs hr0 hdisj
      (fun x => hball x R hR) hsite
    have herr : A*(r*(R^2)⁻¹*energy v univ) < c/2 := by
      calc
        _ ≤ A*(r*(R^2)⁻¹*E) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (en u p T ht hu _ ht') (by positivity)) hA.le
        _ = A*(R^2)⁻¹*E*r := by ring
        _ < _ := hr'.2
    exact (get_card hc hn herr hsum).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hG)
  have hlim := le_liminf_of_le (f := 𝓝[>] (0:ℝ)) (by isBoundedDefault) eve
  have heq : ENNReal.ofReal C * ENNReal.ofReal ((F.card:ℝ)/C) = F.card := by
    rw [← ENNReal.ofReal_mul hC.le,
      show C*((F.card:ℝ)/C) = (F.card:ℝ) by field_simp, ENNReal.ofReal_natCast]
  exact heq.ge.trans (mul_le_mul_right hlim _)

end Counting
end CriticalFlow
