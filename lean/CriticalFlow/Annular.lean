-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Concentrate

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Propagation

theorem singular_site {u : Velocity} {μ P s : ℝ} {D : Finset Site}
    (he : epoch u (Ico (-1) 0) μ P s D)
    (hs : singular u univ (Ico (-1) 0) 0 0) : ∃ k ∈ D, ‖point k‖ ≤ 12 := by
  obtain ⟨t,ht,x,hx,hv⟩ := hs.2 (1/2) (by norm_num) μ
  have hP : 0 < P := by linarith [he.1]
  have hst : s ≤ t := by
    linarith [he.2.2.1,show 0 < 1/(4*P) by positivity,ht.2.1]
  by_contra! hbad
  apply hv.not_ge
  apply (he.2.2.2.2.1 t ht.1 hst x ?_).1
  intro k hk y hy
  have hh := dist_triangle (0 : Space) x (point k)
  have hx' := mem_ball.mp hx.2
  rw [dist_zero_left,dist_zero_left] at hh
  rw [dist_zero_right] at hx'
  linarith [dist_triangle x y (point k),cube_radius hy,hbad _ hk]

theorem polynomial_comp {F G : ℝ → ℝ} (hf : PolynomialBound F) (hg : PolynomialBound G) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ x : ℝ, 2 ≤ x → 2 ≤ G x → F (G x) ≤ x^d := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨r,hr,hr'⟩ := hg
  refine ⟨r*p,by nlinarith,?_⟩
  intro x hx h
  rw [rpow_mul (by linarith : 0 ≤ x)]
  exact (hp' _ h).2.trans (rpow_le_rpow (hr' x hx).1 (hr' x hx).2 (by linarith))

/-- The single-scale concentration persists on the same compact set through
all earlier observation times, before taking the weak trace. -/
def BeforeTrace (a C : ℝ) : Prop :=
  ∀ M : ℝ, 2 ≤ M → ∀ (u : Velocity) (p : Pressure),
    ClassicalFlow u p (Ico (-1) 0) → tailEnergy (u (-1)) a ≤ M →
    singular u univ (Ico (-1) 0) 0 0 →
    let K := M^C
    ∃ E : Set Space, IsCompact E ∧ E ⊆ annulus 0 1 K ∧
      ∀ t ∈ Ico (-K⁻¹) 0, exp (-K) ≤ energy (u t) E ∧
        ∀ x ∈ E, ∀ y ∈ ball x 1, ‖u t y‖ + √(gradSq (u t) y) ≤ K

theorem soften {u : Velocity} {J : Set ℝ} {P s K L : ℝ}
    (h : RegularEnergy u J P s K) (hl : K ≤ L) :
    RegularEnergy u J P s L := by
  obtain ⟨E,hE,hsub,h⟩ := h
  refine ⟨E,hE,fun x hx => ⟨(hsub hx).1,(hsub hx).2.trans_le hl⟩,?_⟩
  intro t ht ht' hi
  obtain ⟨hb,he⟩ := h t ht ht' hi
  exact ⟨fun x hx y hy => (hb x hx y hy).trans hl,(exp_le_exp.mpr (neg_le_neg hl)).trans he⟩

end Propagation

open Propagation

/-- Proposition 4.1 and the open-top normalized concentration used in
Corollary 4.2, conditional on the exceptional cube theorem. -/
theorem annular_family (epochs : EpochTheorem) (tao : Tao41) (tao' : Tao43)
    (ext : SmoothExtension) (cut : SmoothCutoffs) (law : VorticityEquation) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ m →
      ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ AnnularConcentration a μ ∧ BeforeTrace a C := by
  obtain ⟨b,K,hb,hK,hrecover⟩ :=
    recover_epoch cut (propagate (slab_estimate tao cut ext) (transfer tao' ext law) law)
  obtain ⟨μ₀,hμ₀,hep⟩ := epochs
  refine ⟨min (min μ₀ b) 1,by positivity,min_le_right _ _,?_⟩
  intro μ hm hmin
  have hm' : μ ≤ b := hmin.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm'' : μ ≤ 1 := hmin.trans (min_le_right _ _)
  obtain ⟨a,a₀,B,ha,_,hB,he⟩ := hep μ hm (hmin.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨C,hC,hCK⟩ := polynomial_comp hK (PolynomialBound.scale hB.le)
  refine ⟨a,C,ha,by linarith,⟨C,by linarith,?_⟩,?_⟩
  · intro M hM u p hu ht hv
    obtain ⟨s,D,hd⟩ := he M hM u p _ hu (Or.inl ⟨rfl,Or.inl ht⟩)
    obtain ⟨_,hr⟩ := hrecover u p _ _ _ _ _ hu.toSolution hd hm' hm''
      (origin_site hd (by norm_num) hv)
    have hCK' := hCK M hM (by linarith [hd.1])
    obtain ⟨E,hE,hsub,h⟩ := soften hr hCK'
    obtain ⟨h₁,h₂⟩ := h 0 (by have := hd.1; exact neg_nonpos.mpr (by positivity)) le_rfl
      (Icc_subset_Icc (by linarith [hd.2.1]) le_rfl)
    refine ⟨E,hE,hsub,fun x hx => h₁ x hx x (mem_ball_self one_pos),h₂,h₂.trans ?_⟩
    have hi : Integrable (fun x => ‖u 0 x‖^2) volume := by
      obtain ⟨L,hL⟩ := hu.u_energy {0} isCompact_singleton (singleton_subset_iff.mpr
        (by norm_num)) 0
      have hl := (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
        ((hL 0 (mem_singleton _)).trans_lt ENNReal.coe_lt_top)
      simpa only [norm_iteratedFDerivWithin_zero,Function.uncurry_apply_pair] using hl.norm.integrable_sq
    exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => @hsub _)
  · intro M hM u p hu ht hv
    obtain ⟨s,D,hd⟩ := he M hM u p _ hu (Or.inr ⟨rfl,ht⟩)
    obtain ⟨hp,hr⟩ := hrecover u p _ _ _ _ _ hu.toSolution hd hm' hm'' (singular_site hd hv)
    have hk := hCK M hM (by linarith [hd.1])
    obtain ⟨E,hE,hsub,h⟩ := soften hr hk
    refine ⟨E,hE,hsub,?_⟩
    intro t ht
    have h₀ : 0 < B*M^B := mul_pos hB (rpow_pos_of_pos (by linarith) _)
    have ht' : -(1/(4*(B*M^B))) ≤ t := by
      rw [one_div]
      exact (neg_le_neg (inv_anti₀ (by positivity) (hp.trans hk))).trans ht.1
    exact (h t ht' ht.2.le (fun x hx => ⟨by linarith [hd.2.1,hx.1],hx.2.trans_lt ht.2⟩)).symm

theorem annular_of_epoch (epochs : EpochTheorem) (tao : Tao41) (tao' : Tao43)
    (ext : SmoothExtension) (cut : SmoothCutoffs) (law : VorticityEquation) :
    ∃ a μ C : ℝ, 0 < a ∧ 0 < μ ∧ μ ≤ 1 ∧ 0 < C ∧ AnnularConcentration a μ ∧ BeforeTrace a C := by
  obtain ⟨m,hm,hm',H⟩ := annular_family epochs tao tao' ext cut law
  obtain ⟨a,C,ha,hC,h⟩ := H m hm le_rfl
  exact ⟨a,m,C,ha,hm,hm',hC,h⟩

end CriticalFlow
