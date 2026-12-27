-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Propagation

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

/-- Recover velocity on a compact subregion of the annulus, so no
global extension is used in a Navier–Stokes equation. -/
theorem finite_recovery (slab : SlabEstimate) (tao : Tao43) (ext : SmoothExtension)
    (law : VorticityEquation) (cut : SmoothCutoffs) :
    ∃ (b : ℝ) (K : ℝ → ℝ), 0 < b ∧ PolynomialBound K ∧
      ∀ P : ℝ, 4 ≤ P → 4*P ≤ K P ∧
      ∀ {u p R μ s D}, Solution u p (ball 0 (2*R)) (Icc (-1) 0) →
      EpochAt u R μ P s D → μ ≤ b → K P ≤ R → μ < ‖u 0 0‖ →
      ∃ S : Set Space, IsCompact S ∧ S ⊆ annulus 0 1 (K P) ∧
        exp (-(K P)) ≤ energy (u 0) S := by
  obtain ⟨Q,hQ,hcut⟩ := cut
  obtain ⟨b,C,A,hb,hC,hA,H⟩ := finite_box slab tao ext law
  refine ⟨b,fun P => budget C Q P (A P),hb,budget_polynomial
    (by linarith) (by linarith) hA,?_⟩
  intro P hp
  obtain ⟨ha,hbox⟩ := H P hp
  obtain ⟨hrk,hhk,hpk⟩ := budget_bounds (Q := Q) hC hp ha
  refine ⟨hpk,?_⟩
  intro u p R μ s D hu he hμ hR hsite
  let a := A P
  let ρ := radius P a
  let L := loss C Q P a
  let K := budget C Q P a
  have hP : 0 < P := by linarith
  have ha' : 0 < a := by unfold a; nlinarith
  have hr : 0 < ρ := by unfold ρ radius; positivity
  have hρ : ρ ≤ R := hrk.trans hR
  have hr' := hr.trans_le hρ
  have ht : (0:ℝ) ∈ Icc s 0 := ⟨by linarith [he.margin,show 0 < 1/(4*P) by positivity],le_rfl⟩
  have hsol := hu.restrict (ball_subset_ball (by linarith : R ≤ 2*R))
    (Icc_subset_Icc_left (by linarith [he.start] : (-1:ℝ) ≤ s))
  obtain ⟨k,hclear,hann,hend⟩ := hbox hsol he hμ hρ hsite
  obtain ⟨χ,hχ,hcomp,hplateau,hsub⟩ := region_cutoff hcut hann
  refine ⟨tsupport χ,hcomp,(fun _ h => ⟨(hsub h).1,(hsub h).2.trans_le hrk⟩),?_⟩
  obtain ⟨v,hv,hagree⟩ := smooth_representative ext hr' hu.velocity
  have hag (x : Space) (hx : x ∈ region k a) : x ∈ ball (0:Space) R :=
    ball_subset_ball hρ (hann hx).2
  have hc (x : Space) (hx : x ∈ region k a) : curl v =ᶠ[𝓝 x] curl (u 0) :=
    curl_congr (hagree x (hag x hx))
  have hcost : volume.real (tsupport χ) * (16*Q*(10*P))^2 ≤ exp L := by
    have hl : 0 ≤ C*a^2 := by positivity
    have hm := mul_le_mul_of_nonneg_right (support_volume hr hsub) (sq_nonneg (16*Q*(10*P)))
    have h₁ : volume.real (tsupport χ)*(16*Q*(10*P))^2 ≤ L :=
      hm.trans (le_add_of_nonneg_left hl)
    linarith [add_one_le_exp L]
  have hlow : exp (-L) ≤ energy (curl v) (movedBox k a) := by
    have h₁ : C*a^2 ≤ L := by
      have hv' : 0 ≤ unitVolume := measureReal_nonneg
      change C*a^2 ≤ C*a^2 + unitVolume * ρ^3 * (16*Q*(10*P))^2
      exact le_add_of_nonneg_right (by positivity)
    apply (exp_le_exp.mpr (neg_le_neg h₁)).trans
    have heq : energy (curl v) (movedBox k a) = energy (curl (u 0)) (movedBox k a) := by
      apply setIntegral_congr_fun (moved_measurable _ _)
      intro x hx
      have hx' := region_buffer hx (mem_ball_self (by norm_num))
      simp only [(hc x hx').eq_of_nhds]
    rw [heq,← moved_energy]
    unfold boxField reverseField vorticity at hend
    simpa only [sub_zero] using hend
  have heq : energy (u 0) (tsupport χ) = energy v (tsupport χ) := by
    apply setIntegral_congr_fun (isClosed_tsupport _).measurableSet
    intro x hx
    simp only [(hagree x (hag x (hχ.supp hx))).eq_of_nhds]
  rw [heq]
  apply (exp_le_exp.mpr (by linarith : -K ≤ -3*L)).trans
  refine recover hχ hQ hv hcomp (moved_measurable k a) hplateau ?_ hlow hcost
  intro x hx
  obtain ⟨z,hz,hx'⟩ := region_mem hx
  have h := (good_region he hclear ht (hag x hx) hz hx').2
  have hd := smooth_second isOpen_ball hsol ht (hag x hx)
  rw [gradSq_congr (hc x hx),(hc x hx).eq_of_nhds]
  unfold jet at h
  linarith [curl_grad_norm hd,curl_norm (u 0) x,sqrt_nonneg (gradSq (u 0) x),
    norm_nonneg (iteratedFDeriv ℝ 2 (u 0) x)]

end Inside
end CriticalFlow
