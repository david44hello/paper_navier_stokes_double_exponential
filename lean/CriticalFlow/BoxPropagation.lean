-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.BoxSource
public import CriticalFlow.Bounds

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Propagation

/-- The shape of the box is chosen as a function of P alone. Each final
source works for every observation time in the last quarter margin. -/
def BoxEstimate : Prop :=
  ∃ (b C : ℝ) (A : ℝ → ℝ), 0 < b ∧ 1 ≤ C ∧ PolynomialBound A ∧
    ∀ (u : Velocity) (p : Pressure) (J : Set ℝ) (P s μ : ℝ) (D : Finset Site),
    Solution u p univ J → epoch u J μ P s D → μ ≤ b →
    (∃ k ∈ D, ‖point k‖ ≤ 12) →
    100*(1+(10*P)^2) ≤ A P ∧
    ∃ k ∈ D, clearBox D k (A P) ∧
      (∀ z ∈ closure (box (A P)), ∀ y : Space, dist y (shifted (point k) z) ≤ 1 →
        y ∈ annulus 0 1 (200000*P*(A P)^2)) ∧
      ∀ τ : ℝ, -(1/(4*P)) ≤ τ → τ ≤ 0 → Icc s τ ⊆ J →
      exp (-(C*(A P)^2)) ≤ energy (boxField u k τ 0) (box (A P))

theorem propagate (slab : SlabEstimate) (tr : Transfer) (law : VorticityEquation) : BoxEstimate := by
  obtain ⟨C,b,hC,hb,H⟩ := slab
  obtain ⟨B,hB,htr⟩ := tr
  obtain ⟨r,hr,habs⟩ := absorb_box hC
  let A := fun P : ℝ => r + 100*(1+(10*P)^2) + sourceCost B P
  have ha : PolynomialBound A := by
    have h1 := PolynomialBound.id_bound
    have h2 := (PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 10)).mul h1
    have h3 := (PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 1)).add (h2.pow 2)
    exact ((PolynomialBound.constant (by linarith : 0 ≤ r)).add
      ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 100)).mul h3)).add (source_polynomial hB h1)
  refine ⟨b,C+3,A,hb,by linarith,ha,?_⟩
  intro u p J P s μ D hu he hμ hsite
  have hp := he.1
  have hp' : 0 < P := by linarith
  have hB' : 0 < B := by linarith
  have hcost : 0 ≤ sourceCost B P := by unfold sourceCost; positivity
  have har : r ≤ A P := by unfold A; nlinarith
  have hax : 100*(1+(10*P)^2) ≤ A P := by unfold A; linarith
  have hac : sourceCost B P ≤ A P := by unfold A; nlinarith
  obtain ⟨k,hk,_,hclear,hann,t₁,t₂,hsource⟩ := epoch_box he (hr.trans har) hsite
  refine ⟨hax,k,hk,hclear,hann,?_⟩
  intro τ hτ hτ' hJ
  have hs' : 1/2 ≤ τ-s := by linarith [he.2.2.1]
  have hs : τ-s ≤ 1 := by linarith [he.2.1]
  have hfrac : 1/(4*P) ≤ P⁻¹ := by field_simp; norm_num
  have h₁ : s ≤ t₁ := by linarith [hsource.1,inv_pos.mpr hp']
  have h₂ : t₂ ≤ τ := by linarith [hsource.2.1]
  have ht := hu.restrict Subset.rfl ((Icc_subset_Icc h₁ h₂).trans hJ)
  obtain ⟨t₃,t₄,h₃,h₄,hlen,hv⟩ := htr _ _ k P s _ _ hp ht hsource
  have hsm : smooth (vorticity u) univ (Icc s τ) :=
    (law _ _ _ _ isOpen_univ (hu.restrict Subset.rfl hJ)).1
  have hl := source_integral hp hB (hsource.1.trans h₃) (h₄.trans h₂) hlen hsm hv
  obtain ⟨hm,hm',hd,hmd,hda⟩ := slab_params hp hax
  have hsl := reverse_slab he hclear hJ hμ hp'.le hu law
  have hupp := H (τ-s) (10*P) (A P) P⁻¹ (40*P) hs' hs (by linarith)
    hax hm (hm'.trans hs') hd hmd hda _ hsl
  have hEq : -(A P) * P⁻¹ * (40*P) / 4 = -10 * A P := by field_simp; ring
  rw [hEq] at hupp
  exact habs (A P) (sourceCost B P) _ _ har hac
    (integral_nonneg fun _ => sq_nonneg _) hl hupp

end Propagation
end CriticalFlow
