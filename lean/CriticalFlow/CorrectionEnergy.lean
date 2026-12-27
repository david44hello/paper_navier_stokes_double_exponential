-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.LocalHeat
public import CriticalFlow.Pressure.Drift

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace LocalHeat
open Real
open PressureAnalysis

theorem correction_setup (cz : CalderonZygmundDoubleRiesz) (mean : HarmonicRadialMeanValue)
    (pr : SmoothPrimitive)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R A : ℝ}
    (ho : IsOpen Ω) (hi : IsOpen I) (hr : 1 ≤ R) (ha : 0 ≤ A)
    (hb : closedBall 0 (2*R) ⊆ Ω) (ht : Icc (-1:ℝ) 0 ⊆ I)
    (sol : Solution U P Ω I)
    (hcrit : critical U (ball 0 (2*R)) (Icc (-1:ℝ) 0) A) :
    let P₀ := localRieszPressure cz R U
    let b := pressureDrift (harmonicPressure P P₀)
    HarmonicCorrectionSetup U P₀ b R A (9 * cz.C_CZ) (2 * harmonicDriftConst cz) := by
  intro P₀ b
  have hr' : 0 < R := by linarith
  have hΩ : ball (0:Space) (2*R) ⊆ Ω := ball_subset_closedBall.trans hb
  have hsub : ball (0:Space) R ⊆ ball 0 (2*R) := ball_subset_ball (by linarith)
  have hp := harmonicPressure_smooth cz ho hi hr' hb sol
  have harm : ∀ s ∈ I, ∀ z ∈ ball 0 (2*R), lap (harmonicPressure P P₀ s) z = 0 :=
    fun _ hs _ hz => harmonicPressure_lap_eq_zero cz ho hi hr' hb sol hs hz
  refine ⟨sol.velocity.mono (prod_mono ht hΩ),fun s hs y hy => sol.solenoidal s (ht hs) y (hΩ hy),
    hcrit,(localRieszPressure_smooth cz ho hi hr' hb sol.velocity).mono (prod_mono ht hsub),?_,
    ?_,fun y _ => pressureDrift_at_neg_one _ y,
    fun _ hs _ hy => pressureDrift_lap_eq_zero hi ht hp harm hs (hsub hy),
    fun _ hs _ hy => pressureDrift_divV_eq_zero hi ht hp harm hs (hsub hy),
    fun _ hs _ hy => pressureDrift_curl_eq_zero hi ht hp hs (hsub hy),
    fun _ hs _ hy => pressureDrift_harmonic_bound cz mean ho hi hr ha hb ht sol hcrit hs hy,?_⟩
  · intro s hs
    obtain ⟨h₁,h₂⟩ := localRieszPressure_l3_2_bound cz ho hi hb ht sol.velocity hcrit ha hs
    let f := fun z => |P₀ s z|^(3/2:ℝ)
    have hn (z) : 0 ≤ f z := rpow_nonneg (abs_nonneg _) _
    have hf : Integrable f := h₁
    have hnn : 0 ≤ ∫ z, f z := integral_nonneg hn
    refine ⟨h₁.integrableOn,?_⟩
    calc
      _ ≤ ∫ z, f z := setIntegral_le_integral hf (Eventually.of_forall hn)
      _ = ((∫ z, f z)^(2/3:ℝ))^(3/2:ℝ) := by rw [← rpow_mul hnn]; norm_num
      _ ≤ _ := rpow_le_rpow (rpow_nonneg hnn _) h₂ (by norm_num)
  · exact (pr _ _ _ isOpen_ball hi (PressureAnalysis.smooth_grad isOpen_ball hi hp)
      (-1) 0 (by norm_num) ht).mono (prod_mono Subset.rfl hsub)
  · intro s hs y hy
    have hh := correctedVelocity_heat_eq_cz cz ho hi hr' hb ht sol (Ioo_subset_Icc_self hs)
      (hsub hy)
    have hdy := (PressureAnalysis.smooth_slice_contDiffAt ho hi sol.velocity
      (ht (Ioo_subset_Icc_self hs)) (hΩ (hsub hy))).differentiableAt (by simp)
    have hdiv := sol.solenoidal s (ht (Ioo_subset_Icc_self hs)) y (hΩ (hsub hy))
    rw [divTensor_eq_fderiv_of_divV_eq_zero hdy hdy hdiv,
      ← divOuter_eq_fderiv hdy hdy hdiv]
    exact hh

/-- The local energy bound after constructing the harmonic correction. -/
theorem correction_energy (cz : CalderonZygmundDoubleRiesz) (mean : HarmonicRadialMeanValue)
    (pr : SmoothPrimitive) {B : ℝ} (heat : HeatSemigroupTextbook B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R A : ℝ},
      IsOpen Ω → IsOpen I → 2 ≤ A → A ≤ R → closedBall 0 (2*R) ⊆ Ω →
      Icc (-1:ℝ) 0 ⊆ I → Solution U P Ω I →
      critical U (ball 0 (2*R)) (Icc (-1:ℝ) 0) A →
      let b := pressureDrift (harmonicPressure P (localRieszPressure cz R U))
      let w := localRemainder U b sliceCutoff R
      ∀ s ∈ Icc (-1:ℝ) 0, energy (w s) (ball (0:Space) (3*R/4)) +
        (∫ σ in Icc (-1:ℝ) 0, ∫ y in ball (0:Space) (3*R/4), gradSq (w σ) y) ≤
        C*(1+A)^4 := by
  obtain ⟨C,hc,H⟩ := localRemainder_energy_estimate
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) cz.C_CZ_pos.le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (harmonicDriftConst_pos cz).le) heat
  refine ⟨C,hc,?_⟩
  intro U P Ω I R A ho hi ha hr hb ht sol hc
  exact (H R A ha hr _ _ _ (correction_setup cz mean pr ho hi
    (by linarith) (by linarith) hb ht sol hc)).2

end LocalHeat
end CriticalFlow
