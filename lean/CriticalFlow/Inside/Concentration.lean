-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Recovery
public import CriticalFlow.Local

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

/-- Rescaling inside the original cylinder places the doubled closed
ball in the domain and preserves the critical bound. -/
theorem rescale_local {ℓ R r t s A : ℝ} {x y : Space} {u : Velocity} {p : Pressure}
    (hℓ : 0 < ℓ) (hr : 0 < r) (hR : 2 ≤ R) (hr' : r ≤ ℓ/R)
    (hs : s ∈ Icc (t-ℓ^2) t) (hy : y ∈ ball x ℓ)
    (h : localFlow u p x t ℓ)
    (hc : critical u (ball x (4*ℓ)) (Icc (t-4*ℓ^2) t) A) :
    ∃ Ω I, IsOpen Ω ∧ IsOpen I ∧ closedBall (0:Space) (2*R) ⊆ Ω ∧
      Icc (-1:ℝ) 0 ⊆ I ∧ Solution (rescale u y s r) (rescalePressure p y s r) Ω I ∧
      critical (rescale u y s r) (ball 0 (2*R)) (Icc (-1:ℝ) 0) A := by
  obtain ⟨Ω,I,ho,hi,hb,ht,sol⟩ := h
  have hl := (le_div_iff₀ (by linarith : 0 < R)).mp hr'
  have hrℓ : r ≤ ℓ := by nlinarith
  have htime (σ : ℝ) (hσ : σ ∈ Icc (-1:ℝ) 0) : s+r^2*σ ∈ Icc (t-4*ℓ^2) t := by
    have he := mul_le_mul_of_nonneg_left hσ.1 (sq_nonneg r)
    have hf := mul_le_mul_of_nonneg_left hσ.2 (sq_nonneg r)
    constructor <;> nlinarith [hs.1,hs.2]
  have hball : closedBall y (r*(2*R)) ⊆ ball x (4*ℓ) := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle z y x]
  have hscaled := PressureAnalysis.rescale_solution ho hi sol y s r
  refine ⟨_,_,ho.preimage (by fun_prop : Continuous (fun z : Space => y+r • z)),
    hi.preimage (by fun_prop : Continuous (fun σ : ℝ => s+r^2*σ)),?_,
    fun _ hσ => ht (htime _ hσ),hscaled,?_⟩
  · intro z hz
    apply hb
    apply ball_subset_closedBall
    apply hball
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [mem_closedBall,dist_zero_right] at hz
    exact mul_le_mul_of_nonneg_left hz hr.le
  intro σ hσ
  have hm := hc.restrict (ball_subset_closedBall.trans hball) Subset.rfl _ (htime _ hσ)
  have hsm : ContinuousOn (rescale u y s r σ) (closedBall 0 (2*R)) := by
    apply hscaled.velocity.continuousOn.comp
      (show ContinuousOn (fun z : Space => (σ,z)) _ by fun_prop)
    intro z hz
    refine ⟨ht (htime _ hσ),hb (ball_subset_closedBall (hball ?_))⟩
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [mem_closedBall,dist_zero_right] at hz
    exact mul_le_mul_of_nonneg_left hz hr.le
  exact ⟨((hsm.norm.pow 3).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall, (PressureAnalysis.rescale_cubeMass _ _ _ _ _ _ hr).trans_le hm.2⟩

theorem local_concentration (epochs : LocalEpoch) (tao : Tao41) (gauss : Tao43)
    (ext : SmoothExtension) (cut : SmoothCutoffs) (law : VorticityEquation) :
    InteriorConcentration := by
  obtain ⟨b,K,hb,hK,recov⟩ := finite_recovery (slab_estimate tao cut ext) gauss ext law cut
  obtain ⟨μ₀,hμ₀,ep⟩ := epochs
  let μ := min (min μ₀ b) 1
  have hμ : 0 < μ := by unfold μ; positivity
  obtain ⟨P,L,hP,hL,hep⟩ := ep μ hμ ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨d,hd,hcomp⟩ := polynomial_comp hK hP
  let G := fun A : ℝ => A+L A+4*A^d
  have hg : PolynomialBound G :=
    (PolynomialBound.id_bound.add hL).add
      ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 4)).mul
        (PolynomialBound.id_bound.rpow (by linarith)))
  obtain ⟨n,hn,hg'⟩ := hg
  refine ⟨n,μ,hn,hμ,min_le_right _ _,?_⟩
  intro A hA
  obtain ⟨hp,hl,hdata⟩ := hep A hA
  have hA' : 0 < A := by linarith
  have hpow := rpow_pos_of_pos hA' d
  let R := G A
  have hra : A ≤ R := by unfold R G; linarith
  have hrL : L A ≤ R := by unfold R G; linarith
  have hr : 2 ≤ R := hA.trans hra
  have hk : K (P A) ≤ R/4 := by
    unfold R G
    linarith [hcomp A hA (by linarith)]
  refine ⟨R,hra,(hg' A hA).2,?_⟩
  intro ℓ hℓ u p x t hu hc s hs y hy r hr' hr'' hv
  obtain ⟨Ω,I,ho,hi,hb',ht,sol,hcrit⟩ := rescale_local hℓ hr' hr hr'' hs hy hu hc
  obtain ⟨s₀,D,hd'⟩ := hdata R hrL _ _ Ω I ho hi hb' ht sol hcrit
  have hball : ball (0:Space) (2*(R/4)) ⊆ Ω :=
    (ball_subset_ball (by linarith : 2*(R/4) ≤ 2*R)).trans (ball_subset_closedBall.trans hb')
  have hm : μ ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hbig : μ < ‖rescale u y s r 0 0‖ := by
    simpa [rescale,norm_dilate _ _ hr'] using hv
  obtain ⟨S,_,hS,h₀⟩ := (recov _ hp).2 (sol.restrict hball ht) hd' hm hk hbig
  have hsub : S ⊆ annulus 0 1 R := fun z hz =>
    ⟨(hS hz).1,(hS hz).2.trans_le (by linarith)⟩
  have hint : IntegrableOn (fun z => ‖rescale u y s r 0 z‖^2) (annulus 0 1 R) := by
    have hc' : ContinuousOn (rescale u y s r 0) (closedBall 0 R) :=
      sol.velocity.continuousOn.comp
        (show Continuous (fun z : Space => ((0:ℝ),z)) by fun_prop).continuousOn
        (fun _ hz => ⟨ht (by simp),hb' (closedBall_subset_closedBall (by linarith) hz)⟩)
    exact ((hc'.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (fun _ hz => ball_subset_closedBall hz.2)
  have h₁ := h₀.trans (setIntegral_mono_set hint (Eventually.of_forall fun _ =>
    sq_nonneg _) (Eventually.of_forall hsub))
  change exp (-(K (P A))) ≤ energy (dilate (u (s+r^2*0)) y r) (annulus 0 1 R) at h₁
  rw [mul_zero,add_zero,scaled_annulus _ _ hr',one_mul] at h₁
  rw [mul_comm r]
  exact (le_div_iff₀ hr').mp ((exp_le_exp.mpr (by linarith)).trans h₁)

theorem local_bound (epochs : LocalEpoch) (tao : Tao41) (gauss : Tao43)
    (ext : SmoothExtension) (cut : SmoothCutoffs) (law : VorticityEquation) :
    LocalBound := local_of_concentration (local_concentration epochs tao gauss ext cut law)

end Inside
end CriticalFlow
