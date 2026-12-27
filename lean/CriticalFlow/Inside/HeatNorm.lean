-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Energy

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open LocalHeat

lemma norm_of_moment {f : Space → Space} {n : ℕ} {B : ℝ}
    (hc : Continuous f) (hn : 0 < n) (hb : 0 ≤ B)
    (hi : Integrable (fun x => ‖f x‖^n)) (he : (∫ x, ‖f x‖^n) ≤ B^n) (S : Set Space) :
    MemLp f n (volume.restrict S) ∧ (eLpNorm f n (volume.restrict S)).toReal ≤ B := by
  have h₀ : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfi : MemLp f n volume := by
    rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable h₀ (by simp)]
    simpa using hi
  refine ⟨hfi.restrict _, (ENNReal.toReal_mono hfi.eLpNorm_ne_top
    (eLpNorm_mono_measure f Measure.restrict_le_self)).trans ?_⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm h₀ (by simp) hfi]
  simp only [ENNReal.toReal_natCast,rpow_natCast]
  have hnn : 0 ≤ ∫ x, ‖f x‖^n := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (rpow_nonneg hnn _)]
  apply (rpow_le_rpow hnn he (show 0 ≤ (n:ℝ)⁻¹ by positivity)).trans
  rw [← rpow_natCast B n,← rpow_mul hb,mul_inv_cancel₀ hn',rpow_one]

theorem heat_bounds {B : ℝ} (heat : HeatSemigroupTextbook B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U P₀ b R A c₀ c₁}, 2 ≤ A → A ≤ R →
      HarmonicCorrectionSetup U P₀ b R A c₀ c₁ →
      let e := heatEvolution (solenoidalExtension (U (-1)) sliceCutoff R)
      smooth e (ball 0 (2*R)) (Ioc (-1) 0) ∧
      (∀ t ∈ Icc (-1:ℝ) 0, MemLp (e t) 3 (volume.restrict (ball 0 R)) ∧
        (eLpNorm (e t) 3 (volume.restrict (ball 0 R))).toReal ≤ C*A) ∧
      ∀ t ∈ Ioc (-1:ℝ) 0, MemLp (e t) 6 (volume.restrict (ball 0 R)) ∧
        (eLpNorm (e t) 6 (volume.restrict (ball 0 R))).toReal ≤ C*A*(1+t)^(-(1/4):ℝ) := by
  have hz := isSliceCutoff_sliceCutoff
  obtain ⟨K,hk,hg⟩ := hz.exists_grad_bound
  let D := 4 + 32*K^3
  have hd : 1 ≤ D := by unfold D; linarith [pow_pos hk 3]
  have hd' : 0 < D := by linarith
  have hb := heat.C_heat_pos
  let C := D+B*D
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro U P₀ b R A c₀ c₁ ha hr H e
  have hR : 0 < R := by linarith
  have hA : 0 < A := by linarith
  have ht : (-1:ℝ) ∈ Icc (-1:ℝ) 0 := by norm_num
  have hf := slice_contDiffOn H.U_smooth ht
  let f := solenoidalExtension (U (-1)) sliceCutoff R
  have hsm : ContDiff ℝ ∞ f := contDiff_solenoidalExtension hR hz hf
  have hs : HasCompactSupport f := hasCompactSupport_solenoidalExtension hR hz
  have he : smooth e univ (Icc (-1) 0) := heat.evolution_smooth f hsm hs
  have hcont (s) (hs' : s ∈ Icc (-1:ℝ) 0) : Continuous (e s) :=
    (Regular.contDiff_slice_of_smooth he hs').continuous
  have h₃ : cubeMass f univ ≤ (D*A)^3 := by
    obtain ⟨hi,h⟩ := H.U_critical _ ht
    refine (cubeMass_solenoidalExtension_le hR hA.le hk.le hz hg hf
      (H.U_solenoidal _ ht) hi h).trans ?_
    rw [mul_pow]
    have hd3 : D ≤ D^3 := by simpa using pow_le_pow_right₀ hd (by decide : 1 ≤ 3)
    exact mul_le_mul_of_nonneg_right hd3 (by positivity)
  refine ⟨he.mono (prod_mono Ioc_subset_Icc_self (subset_univ _)),?_,?_⟩
  · intro t ht'
    obtain ⟨hi,h⟩ := heat.l3_contraction f hsm hs (t+1) (by linarith [ht'.1])
    have hl : (∫ y : Space, ‖e t y‖^3) ≤ (C*A)^3 := by
      have hle := h.trans h₃
      rw [cubeMass,setIntegral_univ] at hle
      exact hle.trans (by have : D ≤ C := le_add_of_nonneg_right (by positivity); gcongr)
    simpa using norm_of_moment (hcont t ht') (by norm_num : 0 < 3) (by positivity : 0 ≤ C*A) hi hl (ball 0 R)
  intro t ht'
  have htp : 0 < t+1 := by linarith [ht'.1]
  obtain ⟨hi,h⟩ := heat.l3_to_l6_smoothing f hsm hs (t+1) htp
  have hn : 0 ≤ cubeMass f univ := integral_nonneg fun _ => by positivity
  have hl : (∫ y : Space, ‖e t y‖^6) ≤ (C*A*(1+t)^(-(1/4):ℝ))^6 := by
    refine h.trans ?_
    have hpow : ((1+t)^(-(1/4):ℝ))^6 = (t+1)^(-(3:ℝ)/2) := by
      rw [add_comm,← rpow_natCast _ 6, ← rpow_mul htp.le]
      norm_num
    calc
      _ ≤ B^6*(t+1)^(-(3:ℝ)/2)*((D*A)^3)^2 := by gcongr
      _ = (B*D*A*(1+t)^(-(1/4):ℝ))^6 := by
        rw [mul_pow _ ((1+t)^(-(1/4):ℝ)),hpow]
        ring
      _ ≤ _ := by
        have : B*D ≤ C := le_add_of_nonneg_left hd'.le
        have htp' : 0 < 1+t := by linarith
        gcongr
  have htp' : 0 < 1+t := by linarith
  simpa using norm_of_moment (hcont t (Ioc_subset_Icc_self ht')) (by norm_num : 0 < 6)
    (by positivity : 0 ≤ C*A*(1+t)^(-(1/4):ℝ)) hi hl (ball 0 R)

end Inside
end CriticalFlow
