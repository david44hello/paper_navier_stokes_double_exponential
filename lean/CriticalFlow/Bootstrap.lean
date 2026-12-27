-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Definitions

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- Absorb the nonlinear flux whenever energy and forcing are below b. -/
private theorem absorb_flux {C E γ J b : ℝ} (hc : 1 ≤ C) (he : 0 ≤ E)
    (hg : 0 ≤ γ) (hb : 8*C^2*b ≤ 1) (hE : E ≤ b) (hγ : γ ≤ b)
    (h : E ≤ C * (γ + J + (E+γ)^(3/2 : ℝ))) :
    E ≤ 2*C * (J + 2*γ) := by
  have hc0 : 0 < C := by linarith
  have hv : 0 ≤ E+γ := add_nonneg he hg
  have hs : 2*C * √(E+γ) ≤ 1 := by
    have hh : (2*C * √(E+γ))^2 ≤ 1 := by
      rw [mul_pow, sq_sqrt hv]
      linarith only [hb,mul_le_mul_of_nonneg_left hE (sq_nonneg C),
        mul_le_mul_of_nonneg_left hγ (sq_nonneg C)]
    nlinarith
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add_of_nonneg hv (by norm_num) (by norm_num), rpow_one, ← sqrt_eq_rpow] at h
  linarith only [h,mul_le_mul_of_nonneg_right hs hv,mul_le_mul_of_nonneg_right hc hg,hg]

/-- On a closed interval ending before the terminal time, the energy is
bounded by Gronwall as long as the first-exit threshold is respected. -/
private theorem energy_until {E : ℝ → ℝ} {C γ t : ℝ} (hc : 1 ≤ C) (hg : 0 ≤ γ)
    (ht : -1 ≤ t) (ht' : t ≤ 0) (hcont : Continuous E)
    (hpos : ∀ x ∈ Icc (-1) t, 0 ≤ E x)
    (h : ∀ x ∈ Icc (-1) t, E x ≤ 2*C * ((∫ y in (-1 : ℝ)..x, E y) + 2*γ)) :
    E t ≤ 4*C*exp (2*C)*γ := by
  let F := fun x => (∫ y in (-1 : ℝ)..x, E y) + 2*γ
  have hd (x : ℝ) : HasDerivAt F (E x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter volume _) hcont.continuousAt).add_const _
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hstart : ‖F (-1)‖ ≤ 2*γ := by simp [F,Real.norm_eq_abs,abs_of_nonneg hg]
  have hstep (x : ℝ) (hx : x ∈ Ico (-1) t) : ‖E x‖ ≤ 2*C * ‖F x‖ + 0 := by
    have hx' := Ico_subset_Icc_self hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hpos x hx'),add_zero,Real.norm_eq_abs]
    exact (h x hx').trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith))
  have hg' := norm_le_gronwallBound_of_norm_deriv_right_le
    hF.continuousOn (fun x _ => (hd x).hasDerivWithinAt) hstart hstep t ⟨ht,le_rfl⟩
  rw [gronwallBound_ε0,Real.norm_eq_abs] at hg'
  have he : 2*C * (t - -1) ≤ 2*C := by nlinarith
  calc
    _ ≤ 2*C * F t := h t ⟨ht,le_rfl⟩
    _ ≤ 2*C * (2*γ * exp (2*C * (t - -1))) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hg') (by linarith)
    _ ≤ 2*C * (2*γ * exp (2*C)) := by have : 0 ≤ C := by linarith
                                      gcongr
    _ = _ := by ring

/-- Section 7 nonlinear local-energy bootstrap. E is extended constantly
past the two ends of any closed interval of interest. The coefficient is
independent of the radius and the number of lattice sites. -/
theorem energy_bootstrap {E : ℝ → ℝ} {C γ t b : ℝ} (hc : 1 ≤ C) (hg : 0 ≤ γ)
    (ht : -1 ≤ t) (ht' : t ≤ 0) (hcont : Continuous E)
    (hpos : ∀ x ∈ Icc (-1) t, 0 ≤ E x) (hinit : E (-1) ≤ C*γ)
    (hb : 8*C^2*b ≤ 1) (hsmall : 4*C*exp (2*C)*γ < b)
    (h : ∀ x ∈ Icc (-1) t, E x ≤ C * (γ + (∫ y in (-1 : ℝ)..x, E y) +
      (E x + γ)^(3/2 : ℝ))) :
    E t ≤ 4*C*exp (2*C)*γ := by
  have hx : 1 ≤ exp (2*C) := one_le_exp_iff.mpr (by linarith)
  have hcg : C*γ ≤ 4*C*exp (2*C)*γ := by
    apply mul_le_mul_of_nonneg_right _ hg
    nlinarith
  have hγ : γ ≤ b := (le_mul_of_one_le_left hg hc).trans (hcg.trans hsmall.le)
  have hinit' := hinit.trans (hcg.trans hsmall.le)
  have aux (z : ℝ) (hz : z ∈ Icc (-1) t) (hl : ∀ x ∈ Icc (-1) z, E x ≤ b) :
      E z ≤ 4*C*exp (2*C)*γ := by
    have hs : Icc (-1) z ⊆ Icc (-1) t := Icc_subset_Icc_right hz.2
    exact energy_until hc hg hz.1 (hz.2.trans ht') hcont (fun x h => hpos x (hs h))
      (fun x h' => absorb_flux hc (hpos _ (hs h')) hg hb (hl _ h') hγ (h _ (hs h')))
  refine aux t ⟨ht,le_rfl⟩ ?_
  intro x hxx
  by_contra! hx'
  obtain ⟨z,hz,hze⟩ := intermediate_value_Icc hxx.1 hcont.continuousOn
    (show b ∈ Icc (E (-1)) (E x) from ⟨hinit',hx'.le⟩)
  have hs : IsCompact (Icc (-1) t ∩ E ⁻¹' {b}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
  obtain ⟨u,hu,hle⟩ := hs.exists_isLeast
    ⟨z,⟨hz.1,hz.2.trans hxx.2⟩,hze⟩
  have hu' : E u = b := hu.2
  apply (ne_of_lt ((aux u hu.1 ?_).trans_lt hsmall)) hu'
  intro v hv
  by_contra! hv'
  obtain ⟨y,hy,hye⟩ := intermediate_value_Icc hv.1 hcont.continuousOn
    (show b ∈ Icc (E (-1)) (E v) from ⟨hinit',hv'.le⟩)
  have huy := hle (show y ∈ Icc (-1) t ∩ E ⁻¹' {b} from
    ⟨⟨hy.1,hy.2.trans (hv.2.trans hu.1.2)⟩,hye⟩)
  have : v = u := le_antisymm hv.2 (huy.trans hy.2)
  exact hv'.ne (this ▸ hu'.symm)

end CriticalFlow
