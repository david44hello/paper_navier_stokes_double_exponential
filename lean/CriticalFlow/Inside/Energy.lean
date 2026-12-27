-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Concentration

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open LocalHeat

theorem uniform_energy
    {C_P C_harm C_heat : ℝ} (hCP : 0 ≤ C_P) (hCharm : 0 ≤ C_harm)
    (H_heat : HeatSemigroupTextbook C_heat) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R A : ℝ), 2 ≤ A → A ≤ R →
      ∀ (U : Velocity) (P₀ : Pressure) (b : Velocity),
        HarmonicCorrectionSetup U P₀ b R A C_P C_harm →
        let χ := energyCutoff R
        let w := localRemainder U b sliceCutoff R
        (∀ s ∈ Icc (-1 : ℝ) 0, (∫ x : Space, ‖χ x • w s x‖^2) ≤ C*(1+A)^4) ∧
        IntegrableOn (fun s => ∫ x : Space, χ x^2 * gradSq (w s) x) (Icc (-1) 0) volume ∧
        (∫ s in Icc (-1:ℝ) 0, ∫ x : Space, χ x^2 * gradSq (w s) x) ≤ C*(1+A)^4 := by
  have hζ : IsSliceCutoff sliceCutoff := isSliceCutoff_sliceCutoff
  obtain ⟨C_ζ, hC_ζ, hgrad_ζ⟩ := hζ.exists_grad_bound
  obtain ⟨C₁, C₂, hC₁, hC₂, hχ_all⟩ := exists_energyCutoff_constants
  let C_ext3 : ℝ := 4 + 32 * C_ζ ^ 3
  let C_b3 : ℝ := 32 * Real.pi / 3 * C_harm ^ 3
  let C_w3 : ℝ := 16 * (1 + C_b3 + C_ext3)
  let C_Z6 : ℝ := 32 * (C_heat ^ 6 * C_ext3 ^ 2 + 256 * Real.pi / 3 * C_harm ^ 6) + 1
  let C_lap : ℝ := 2 * (C₁ ^ 2 + C₂) * ((2 / 3 : ℝ) * C_w3 + 4 * Real.pi / 9)
  let C_sub : ℝ :=
    4 * C₁ * ((2 / 3 : ℝ) * (C_P + 1) ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * C_w3) +
    2 * C₁ * ((1 / 3 : ℝ) * (1 + 2 * C_w3) +
      (2 / 3 : ℝ) * (1 + C_w3 + C_ext3) +
      (2 / 3 : ℝ) * (1 + C_w3 + C_b3))
  let C_tot : ℝ := 2 * (C_lap + C_sub + 2 * C_Z6 ^ (1 / 3 : ℝ) + 1)
  have hCZ6_pos : 0 < C_Z6 := by dsimp [C_Z6]; have := H_heat.C_heat_pos; positivity
  have hClap_nn : 0 ≤ C_lap := by dsimp [C_lap, C_w3, C_b3, C_ext3]; positivity
  have hCsub_nn : 0 ≤ C_sub := by dsimp [C_sub, C_w3, C_b3, C_ext3]; positivity
  refine ⟨C_tot, by dsimp [C_tot]; positivity, fun R A hA hAR U P₀ b H => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hχ : IsEnergyCutoff (energyCutoff R) R C₁ C₂ := hχ_all R hR_pos
  have hmain := localRemainder_energy_bound_of_cutoffs
    hCP hCharm hC_ζ hC₁ hC₂ hζ hgrad_ζ H_heat hA hAR hχ H
  intro χ w
  have heq (s : ℝ) : (∫ y : Space, χ y^2 * gradSq (w s) y) =
      ∫ y in ball (0:Space) R, χ y^2 * gradSq (w s) y := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
    have h₀ : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.tsupport_subset h))
    simp [h₀]
  have hsm := localRemainder_smooth hR_pos hζ H_heat H
  have hc := continuousOn_cutoff_gradSq_integral hχ.smooth hχ.tsupport_subset hsm
  have hd : 0 ≤ ∫ s in Icc (-1:ℝ) 0, ∫ y in ball (0:Space) R, χ y^2 * gradSq (w s) y :=
    integral_nonneg fun _ => integral_nonneg fun _ =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [heq]
  refine ⟨?_,hc.integrableOn_Icc,?_⟩
  · intro s hs
    have he : (∫ y : Space, ‖χ y • w s y‖^2) = energy (fun y => χ y • w s y) (ball 0 R) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
      have h₀ : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.tsupport_subset h))
      simp [h₀]
    exact he.trans_le ((le_add_of_nonneg_right hd).trans (hmain.2.1 s hs))
  · exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
      (hmain.2.1 0 (by norm_num))

end Inside
end CriticalFlow
