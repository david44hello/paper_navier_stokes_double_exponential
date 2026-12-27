-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Box

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

/-- Slab and Gaussian estimates on a finite domain. The size of the
domain is required only after choosing the polynomial box parameter. -/
theorem finite_box (slab : SlabEstimate) (tao : Tao43) (ext : SmoothExtension)
    (law : VorticityEquation) :
    ∃ (b C : ℝ) (A : ℝ → ℝ), 0 < b ∧ 1 ≤ C ∧ PolynomialBound A ∧
    ∀ P : ℝ, 4 ≤ P → 100*(1+(10*P)^2) ≤ A P ∧
    ∀ {u p R μ s D}, Solution u p (ball 0 R) (Icc s 0) → EpochAt u R μ P s D →
    μ ≤ b → radius P (A P) ≤ R → μ < ‖u 0 0‖ →
    ∃ k : Site, clearBox D k (A P) ∧ region k (A P) ⊆ annulus 0 1 (radius P (A P)) ∧
      exp (-(C*(A P)^2)) ≤ energy (boxField u k 0 0) (box (A P)) := by
  obtain ⟨C,b,hC,hb,H⟩ := slab
  obtain ⟨B,hB,htr⟩ := interval_transfer tao ext
  obtain ⟨r,hr,habs⟩ := absorb_box hC
  let A := fun P : ℝ => r + 100*(1+(10*P)^2) + sourceCost B P
  have ha : PolynomialBound A := by
    have h1 := PolynomialBound.id_bound
    have h2 := (PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 10)).mul h1
    have h3 := (PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 1)).add (h2.pow 2)
    exact ((PolynomialBound.constant (by linarith : 0 ≤ r)).add
      ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 100)).mul h3)).add (source_polynomial hB h1)
  refine ⟨b,C+3,A,hb,by linarith,ha,?_⟩
  intro P hp
  have hp' : 0 < P := by linarith
  have hB' : 0 < B := by linarith
  have hcost : 0 ≤ sourceCost B P := by unfold sourceCost; positivity
  have har : r ≤ A P := by unfold A; nlinarith
  have hax : 100*(1+(10*P)^2) ≤ A P := by unfold A; linarith
  have hac : sourceCost B P ≤ A P := by unfold A; nlinarith
  refine ⟨hax,?_⟩
  intro u p R μ s D hu he hμ hR hsite
  obtain ⟨k,_,hclear,hfit,hann,t₁,t₂,hsource⟩ := place he (hr.trans har) hR hsite
  have hs' : 1/2 ≤ 0-s := by linarith [he.margin,show 0 < 1/(4*P) by positivity]
  have hs : 0-s ≤ 1 := by linarith [he.start]
  have h₁ : s ≤ t₁ := by linarith [hsource.1,inv_pos.mpr hp']
  have h₂ : t₂ ≤ 0 := by linarith [hsource.2.1,inv_pos.mpr hp']
  have ht := hu.restrict Subset.rfl (Icc_subset_Icc h₁ h₂)
  obtain ⟨t₃,t₄,h₃,h₄,hlen,hv⟩ :=
    htr _ _ _ _ _ _ hp hsource.2.2.1 (data_of_interval law ht hsource)
  have hsm := (law _ _ _ _ isOpen_ball hu).1
  have hl := source_integral hp hB (hsource.1.trans h₃) (h₄.trans h₂) hlen hsm hfit hv
  obtain ⟨hm,hm',hd,hmd,hda⟩ := slab_params hp hax
  have hbox (z) (hz : z ∈ closure (box (A P))) : shifted (point k) z ∈ ball 0 R :=
    ball_subset_ball hR (hann z hz _ (by simp : dist (shifted (point k) z)
      (shifted (point k) z) ≤ 1)).2
  have hsl := reverse_slab he hclear (Subset.refl _) hbox hμ hp'.le hu law
  have hupp := H (0-s) (10*P) (A P) P⁻¹ (40*P) hs' hs (by linarith)
    hax hm (hm'.trans hs') hd hmd hda _ hsl
  have hEq : -(A P) * P⁻¹ * (40*P) / 4 = -10 * A P := by field_simp; ring
  rw [hEq] at hupp
  refine ⟨k,hclear,?_,habs (A P) (sourceCost B P) _ _ har hac
    (integral_nonneg fun _ => sq_nonneg _) hl hupp⟩
  intro y hy
  obtain ⟨z,hz,hd'⟩ := region_mem hy
  exact hann z hz y hd'

lemma smooth_representative (ext : SmoothExtension)
    {u : Velocity} {R : ℝ} (hr : 0 < R)
    (hu : smooth u (ball 0 (2*R)) (Icc (-1) 0)) :
    ∃ v : Space → Space, ContDiff ℝ ∞ v ∧ ∀ x ∈ ball (0:Space) R, v =ᶠ[𝓝 x] u 0 := by
  have hsub := closedBall_subset_ball (x := (0:Space)) (by linarith : R < 2*R)
  obtain ⟨V,hv,he⟩ := extension_on_ball ext (by norm_num : (-1:ℝ) < 0) hr
    (hu.mono (prod_mono Subset.rfl hsub))
  refine ⟨V 0,hv.comp (show ContDiff ℝ ∞ (fun y : Space => ((0:ℝ),y)) by fun_prop),?_⟩
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy using
    he 0 (by norm_num) (ball_subset_closedBall hy)

lemma curl_congr {v w : Space → Space} {x : Space} (h : v =ᶠ[𝓝 x] w) :
    curl v =ᶠ[𝓝 x] curl w := by
  filter_upwards [eventually_eventuallyEq_nhds.mpr h] with y hy
  simp only [curl,dx,hy.fderiv_eq]

end Inside
end CriticalFlow
