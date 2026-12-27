-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Density
public import CriticalFlow.Slice

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- Persisting energy on each good scale gives a uniform logarithmic
lower bound. The coefficient is chosen before the solution and the
neighborhood. -/
theorem density_of_persistence {a : ℝ} (h : Persistence a) : DensityBound a := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,hd⟩ := cubic_of_energy
  intro L η hL hη
  let K := max 2 ((2+L)^C)
  have hK : 2 ≤ K := le_max_left _ _
  have hk : 0 < K := by linarith
  refine ⟨η * exp (-(D*K))/(8*(2*K)),by positivity,?_⟩
  intro T hT u p hu x hx r₀ hr₀ hrT hden
  obtain ⟨v,hv,hp⟩ := h T hT u p hu x hx
  apply cubeMass_log_lower_bound_of_persistence hT hr₀ hrT hL hK hu hη hden hd
  · intro r hr hr' hl t ht hlt
    let k := (2+tail u T a r)^C
    have hpos := tail_nonneg u T a hr.le
    have hk₀ : 0 < k := by unfold k; positivity
    have hkk : k ≤ K :=
      (rpow_le_rpow (by linarith : 0 ≤ 2+tail u T a r) (by linarith : 2+tail u T a r ≤ 2+L)
        hC.le).trans (le_max_right _ _)
    have hge : T-r^2/k ≤ t := by
      exact (sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) hk₀ hkk) T).trans ht
    have he := hp r hr hr' t ⟨hge,hlt.le⟩
    rw [ite_eq_right hlt.ne] at he
    have ht' : t ∈ Ico 0 T := by
      have hrd : r^2/K ≤ T := (div_le_self (sq_nonneg _) (by linarith)).trans
        (by nlinarith [sq_sqrt hT.le])
      exact ⟨by linarith,hlt⟩
    have hsub : annulus x (r/2) (k*r) ⊆ annulus x (r/2) (K*r) :=
      fun _ hy => ⟨hy.1,hy.2.trans_le (mul_le_mul_of_nonneg_right hkk hr.le)⟩
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hkk)) hr.le).trans
      (he.trans (setIntegral_mono_set (hu.l2_at ht').norm.integrable_sq.integrableOn
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => @hsub _)))
  · exact fun t ht => hu.integrable_cube ht

end CriticalFlow
