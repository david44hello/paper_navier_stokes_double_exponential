-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Appendix.Homogeneous

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Interior

open Real

theorem bound_curl (mean : CaloricMeanValue) (calcC : CurlCalculus)
    {r R M : ℝ} (hr : 0 < r) (hlt : r < R) (hm : 0 < M) (k : ℕ) :
    ∃ N : ℝ, 0 < N ∧ ∀ (v : Velocity) (pressure : Pressure), Homogeneous v pressure R →
      (∀ s ∈ times R, ∀ y ∈ space R, ‖v s y‖ ≤ M) →
      VecReg (vorticity v) r k N False := by
  obtain ⟨C,hc,H⟩ := mean r R hr hlt k
  refine ⟨M*C,by positivity,?_⟩
  intro v pressure hv hb t ht i α hα x hx
  obtain ⟨φ,hφ,hs,hsub,hi,hc',htest⟩ := H t ht x hx i α hα
  obtain ⟨hsm,hheat⟩ := curl_caloric calcC hv
  refine ⟨?_,fun h => h.elim⟩
  change |pd (component (vorticity v) i) α t x| ≤ _
  rw [htest _ hsm hheat,calcC.ibp R v φ hv.sm hφ hs hsub,← Real.norm_eq_abs]
  apply le_trans (b := ∫ z in region R, M * ‖curl (φ z.1) z.2‖)
  · have hmeas : MeasurableSet (region R) := measurableSet_Ioo.prod measurableSet_ball
    refine norm_integral_le_of_norm_le (hi.const_mul M)
      ((ae_restrict_iff' hmeas).mpr (Eventually.of_forall fun z hz => ?_))
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb _ hz.1 _ hz.2) (norm_nonneg _))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hc' hm.le

theorem homogeneous_reg (mean : CaloricMeanValue) (calcC : CurlCalculus)
    (ell : DivCurlInterior) {r R M : ℝ} (hr : 0 < r) (hlt : r < R)
    (hm : 0 < M) (k : ℕ) :
    ∃ N : ℝ, 0 < N ∧ ∀ (v : Velocity) (pressure : Pressure), Homogeneous v pressure R →
      (∀ s ∈ times R, ∀ y ∈ space R, ‖v s y‖ ≤ M) →
      VecReg v r k N True := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hlt
  have hpos := hr.trans hρ
  obtain ⟨N,hn,H⟩ := bound_curl mean calcC hpos hρ' hm (k+1)
  obtain ⟨C,hc,hE⟩ := ell r ρ hr hρ k M N hm hn
  refine ⟨C,hc,?_⟩
  intro v pressure hv hb t ht
  have htρ := times_mono hr hρ.le ht
  have htR := times_mono hpos hρ'.le htρ
  have hsub : space ρ ⊆ space R := ball_subset_ball hρ'.le
  exact hE (v t) ((smooth_slice_contDiffOn hv.sm htR).mono hsub)
    (fun x hx => hv.div t htR x (hsub hx)) (fun x hx => hb t htR x (hsub hx))
    (H v pressure hv hb t htρ)

end Interior
end CriticalFlow
