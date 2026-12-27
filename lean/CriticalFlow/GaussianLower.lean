-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.GaussianSize

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Gaussian

private theorem at_fixed_time {I : Set ℝ} {K : Set Space} {F : Pressure}
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ K)) (hk : IsCompact K)
    {t : ℝ} (ht : t ∈ I) : IntegrableOn (F t) K volume := by
  have hc : Continuous (fun x : Space => (t,x)) := by fun_prop
  have h : ContinuousOn (F t) K := hf.comp hc.continuousOn (fun x hx => ⟨ht,hx⟩)
  exact h.integrableOn_compact hk

/-- The observed Gaussian controls the vorticity already present in B_D. -/
theorem observed_lower {v : Velocity} {T t₀ D P N : ℝ}
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (ht : 0 < t₀)
    (hT : T = 20000*t₀) (hd : 0 < D) (hp : 0 < P)
    (hn : N = D^2/t₀) (hlarge : 20000 * P ≤ exp N)
    (hl : ∀ t ∈ Icc t₀ (2*t₀), P⁻¹ ≤ energy (v t) (ball 0 D)) :
    exp (-2*N) ≤ gaussianObserved v T (100*D) t₀ := by
  have hT' : 0 < T := by rw [hT]; positivity
  have hn' : 0 < N := by rw [hn]; positivity
  let K := closedBall (0 : Space) (100*D/2)
  let F : Pressure := fun t x => gaussianDensity v T t x * exp (-‖x‖^2/(4*t))
  have hh := continuous_density hv T
  have hf : ContinuousOn (Function.uncurry F) (Icc t₀ (2*t₀) ×ˢ K) := by
    refine hh.continuousOn.mul (Real.continuous_exp.comp_continuousOn ?_)
    exact ((continuous_snd.norm.pow 2).neg.continuousOn).div
      (continuousOn_const.mul continuous_fst.continuousOn)
      (fun z hz => mul_ne_zero (by norm_num) (ht.trans_le hz.1.1).ne')
  have hi : IntegrableOn (fun t => ∫ x in K, F t x) (Icc t₀ (2*t₀)) volume :=
    time_integrable isCompact_Icc (isCompact_closedBall _ _) hf
  have hsub : ball (0 : Space) D ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  calc
    _ ≤ (exp (-N)) * (20000 * P)⁻¹ := by
      rw [show -2*N = -N + -N by ring,exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [exp_neg]
      exact inv_anti₀ (by positivity) hlarge
    _ = ∫ _t in Icc t₀ (2*t₀), (T⁻¹ * exp (-N)) * P⁻¹ := by
      rw [setIntegral_const,smul_eq_mul,volume_real_Icc_of_le (by linarith),hT]
      field_simp
      ring
    _ ≤ _ := by
      have hic : IntegrableOn (fun _ : ℝ => (T⁻¹ * exp (-N)) * P⁻¹) (Icc t₀ (2*t₀)) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      refine setIntegral_mono_on hic hi measurableSet_Icc ?_
      intro t h
      have hf' := at_fixed_time (F := F) hf (isCompact_closedBall _ _) h
      have hnn (x : Space) : 0 ≤ F t x :=
        mul_nonneg (add_nonneg (by positivity) (gradSq_nonneg _ _)) (exp_pos _).le
      refine (mul_le_mul_of_nonneg_left (hl t h) (by positivity : 0 ≤ T⁻¹*exp (-N))).trans ?_
      refine le_trans ?_ (setIntegral_mono_set hf' (Eventually.of_forall hnn)
        (Eventually.of_forall fun _ => @hsub _))
      have he : IntegrableOn (fun x => ‖v t x‖^2) (ball 0 D) volume :=
        ((((smooth_slice hv t).continuous.norm.pow 2).continuousOn).integrableOn_compact
          (isCompact_closedBall (0 : Space) D)).mono_set ball_subset_closedBall
      unfold energy
      rw [← integral_const_mul]
      refine setIntegral_mono_on (he.const_mul _) (hf'.mono_set hsub) measurableSet_ball ?_
      intro x hx
      rw [mem_ball,dist_zero_right] at hx
      have hg : -N ≤ -‖x‖^2/(4*t) := by
        rw [le_div_iff₀ (by linarith [h.1])]
        have heq := (eq_div_iff ht.ne').mp hn
        nlinarith [norm_nonneg x,mul_le_mul_of_nonneg_left h.1 hn'.le]
      rw [mul_right_comm]
      exact mul_le_mul (le_add_of_nonneg_right (gradSq_nonneg _ _)) (exp_le_exp.mpr hg)
        (exp_pos _).le (add_nonneg (by positivity) (gradSq_nonneg _ _))

end Gaussian
end CriticalFlow
