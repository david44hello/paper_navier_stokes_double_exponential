-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Pressure.Average

@[expose] public section
noncomputable section

namespace CriticalFlow.PressureAnalysis

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Interval Pointwise

/-! ### Harmonicity of coordinates and first derivatives of `b`, and proof of (6.1) -/

lemma pressureDrift_coord_lap_eq_zero {Ph : Pressure} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (hPh : smooth Ph (ball 0 (2 * R)) I)
    (hharm : ∀ σ ∈ I, ∀ z ∈ ball 0 (2 * R), lap (Ph σ) z = 0)
    {s : ℝ} {z : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hz : z ∈ ball 0 (2 * R)) (i : Fin 3) :
    lap (fun w => pressureDrift Ph s w i) z = 0 := by
  have hb_on := pressureDrift_contDiffOn hI hIsub hPh hs
  have hb2 : ∀ w ∈ ball (0 : Space) (2 * R), ContDiffAt ℝ 2 (pressureDrift Ph s) w :=
    fun w hw => (hb_on.contDiffAt (isOpen_ball.mem_nhds hw)).of_le (by simp)
  have hcoord_lap : lap (fun w => pressureDrift Ph s w i) z =
      (lap (pressureDrift Ph s) z) i := by
    rw [lap, lap, space_sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev : dx (fun w => pressureDrift Ph s w i) j =ᶠ[𝓝 z]
        fun w => dx (pressureDrift Ph s) j w i := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (dx_space_coord ((hb2 w hw).differentiableAt (by norm_num)) j i).symm
    rw [dx_congr_nhds hev j, ← dx_space_coord (differentiableAt_dx_of_contDiffAt2 (hb2 z hz) j) j i]
  rw [hcoord_lap, pressureDrift_lap_eq_zero hI hIsub hPh hharm hs hz]
  simp

lemma dx_harmonic_of_harmonic {h : Space → ℝ} {B : Set Space}
    (hB : IsOpen B) (hh_smooth : ContDiffOn ℝ ∞ h B)
    (hharm : ∀ z ∈ B, lap h z = 0) (k : Fin 3) :
    ∀ z ∈ B, lap (dx h k) z = 0 := by
  intro z hz
  have h_at : ∀ w ∈ B, ContDiffAt ℝ ∞ h w := fun w hw => hh_smooth.contDiffAt (hB.mem_nhds hw)
  have hcomm_sum : lap (dx h k) z = dx (lap h) k z := by
    have hsum_rhs : dx (lap h) k z = ∑ j : Fin 3, dx (dx (dx h j) j) k z := by
      unfold lap
      exact dx_finset_sum Finset.univ (fun j _ => by
        have hj : ContDiffAt ℝ ∞ (dx h j) z :=
          (ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff.contDiffAt.comp z
            ((h_at z hz).fderiv_right (m := ∞) (by simp))
        exact differentiableAt_dx_of_contDiffAt2 (hj.of_le (by simp)) j) k
    rw [hsum_rhs]
    unfold lap
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev1 : dx (dx h k) j =ᶠ[𝓝 z] dx (dx h j) k := by
      filter_upwards [hB.mem_nhds hz] with w hw
      exact dx_comm ((h_at w hw).of_le (by simp)) j k
    rw [dx_congr_nhds hev1 j]
    have hj : ContDiffAt ℝ ∞ (dx h j) z :=
      (ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff.contDiffAt.comp z
        ((h_at z hz).fderiv_right (m := ∞) (by simp))
    exact dx_comm (hj.of_le (by simp)) j k
  rw [hcomm_sum]
  have hev0 : lap h =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [hB.mem_nhds hz] with w hw using hharm w hw
  rw [dx_congr_nhds hev0 k, dx_zero]

/-- Explicit universal kernel constant for the interior harmonic pressure drift estimate (6.1),
depending only on `cz.C_CZ` and the concrete smooth radial kernel `radialKernel`. -/
def harmonicDriftConst (cz : CalderonZygmundDoubleRiesz) : ℝ :=
  let Φ := radialKernel
  let K₀ : ℝ :=
    8 * (∫ w, |Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
    8 * (∫ w, |lap Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
    8 * (∑ j : Fin 3, (∫ w, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
    72 * cz.C_CZ * (∑ i : Fin 3, (∫ w, |dx Φ i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3))
  let K₁ : ℝ := ∑ k : Fin 3,
    (16 * (∫ w, |dx Φ k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
     16 * (∫ w, |lap (dx Φ k) w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
     16 * (∑ j : Fin 3, (∫ w, |dx (dx Φ k) j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
     144 * cz.C_CZ * (∑ i : Fin 3, (∫ w, |dx (dx Φ k) i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)))
  1 + 3 * (K₀ + K₁)

lemma harmonicDriftConst_pos (cz : CalderonZygmundDoubleRiesz) :
    0 < harmonicDriftConst cz := by
  dsimp [harmonicDriftConst]
  have hnn_int : ∀ f : Space → ℝ, ∀ p : ℝ,
      0 ≤ (∫ w : Space, |f w| ^ p) ^ (1 / p) := fun f p =>
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have hnn_32 : ∀ f : Space → ℝ,
      0 ≤ (∫ w : Space, |f w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := fun f =>
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have hnn_3 : ∀ f : Space → ℝ,
      0 ≤ (∫ w : Space, |f w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := fun f =>
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have hK₀ : 0 ≤
      8 * (∫ w, |radialKernel w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
      8 * (∫ w, |lap radialKernel w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
      8 * (∑ j : Fin 3, (∫ w, |dx radialKernel j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
      72 * cz.C_CZ * (∑ i : Fin 3, (∫ w, |dx radialKernel i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) := by
    have hs1 : 0 ≤ ∑ j : Fin 3, (∫ w, |dx radialKernel j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
      Finset.sum_nonneg fun j _ => hnn_3 _
    nlinarith [hnn_32 radialKernel, hnn_32 (lap radialKernel), hs1, cz.C_CZ_pos]
  have hK₁ : 0 ≤ ∑ k : Fin 3,
      (16 * (∫ w, |dx radialKernel k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
       16 * (∫ w, |lap (dx radialKernel k) w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
       16 * (∑ j : Fin 3, (∫ w, |dx (dx radialKernel k) j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
       144 * cz.C_CZ *
        (∑ i : Fin 3, (∫ w, |dx (dx radialKernel k) i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3))) := by
    refine Finset.sum_nonneg fun k _ => ?_
    have hs2 : 0 ≤ ∑ j : Fin 3, (∫ w, |dx (dx radialKernel k) j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
      Finset.sum_nonneg fun j _ => hnn_3 _
    nlinarith [hnn_32 (dx radialKernel k), hnn_32 (lap (dx radialKernel k)), hs2, cz.C_CZ_pos]
  linarith

lemma space_norm_le_sum_abs (v : Space) : ‖v‖ ≤ ∑ i : Fin 3, |v i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin 3, |v i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin 3, (v i) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
        simp [Fin.sum_univ_three]
      _ = |v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2 := by simp [sq_abs]
      _ ≤ (|v 0| + |v 1| + |v 2|) ^ 2 := by
        nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
      _ = (∑ i : Fin 3, |v i|) ^ 2 := by simp [Fin.sum_univ_three]
  have hsum_nn : 0 ≤ ∑ i : Fin 3, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg (v i)
  nlinarith [norm_nonneg v]

lemma opNorm_fderiv_le_sum_dx {f : Space → Space} {y : Space} :
    ‖fderiv ℝ f y‖ ≤ ∑ k : Fin 3, ∑ i : Fin 3, |dx f k y i| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => abs_nonneg _) fun w => ?_
  rw [fderiv_apply_eq_sum_dx]
  calc
    ‖∑ k : Fin 3, w k • dx f k y‖ ≤ ∑ k : Fin 3, ‖w k • dx f k y‖ := norm_sum_le _ _
    _ = ∑ k : Fin 3, |w k| * ‖dx f k y‖ := by
      refine Finset.sum_congr rfl fun k _ => by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k : Fin 3, ‖w‖ * (∑ i : Fin 3, |dx f k y i|) := by
      refine Finset.sum_le_sum fun k _ =>
        mul_le_mul (coord_le_norm w k) (space_norm_le_sum_abs (dx f k y))
          (norm_nonneg _) (norm_nonneg w)
    _ = (∑ k : Fin 3, ∑ i : Fin 3, |dx f k y i|) * ‖w‖ := by
      rw [← Finset.mul_sum, mul_comm]

set_option maxHeartbeats 900000 in
/-- Raw scale-uniform harmonic averaging bound valid for all `R > 0`, `A ≥ 0` on `B_R × [-1, 0]`
:
`‖b(s, y)‖ + R ‖D b(s)(y)‖ ≤ C * (A / R + A / R³ + A² / R³)`. -/
theorem pressureDrift_harmonic_bound_raw
    (cz : CalderonZygmundDoubleRiesz) (hmvp : HarmonicRadialMeanValue)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R A : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hA : 0 ≤ A)
    (hsub : closedBall 0 (2 * R) ⊆ Ω) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (sol : Solution U P Ω I)
    (hcrit : critical U (ball 0 (2 * R)) (Icc (-1 : ℝ) 0) A)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 R) :
    let P₀ := localRieszPressure cz R U
    let b := pressureDrift (harmonicPressure P P₀)
    ‖b s y‖ + R * ‖fderiv ℝ (b s) y‖ ≤
      harmonicDriftConst cz * (A / R + A / R ^ 3 + A ^ 2 / R ^ 3) := by
  intro P₀ b
  let Ph := harmonicPressure P P₀
  let ρ : ℝ := R / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_inv : ρ⁻¹ = 2 / R := by dsimp [ρ]; field_simp [hR.ne']
  have hcb_sub : closedBall y ρ ⊆ ball (0 : Space) (2 * R) :=
    closedBall_half_subset_two_mul hR hy
  have hPh : smooth Ph (ball 0 (2 * R)) I :=
    harmonicPressure_smooth cz hΩ hI hR hsub sol
  have hPh_harm : ∀ σ ∈ I, ∀ z ∈ ball 0 (2 * R), lap (Ph σ) z = 0 :=
    fun _ hσ _ hz => harmonicPressure_lap_eq_zero cz hΩ hI hR hsub sol hσ hz
  have hb_smooth : ContDiffOn ℝ ∞ (b s) (ball 0 (2 * R)) :=
    pressureDrift_contDiffOn hI hIsub hPh hs
  let Φ := radialKernel
  -- Part 1: Pointwise bound on `|b s y i|` via radial averaging with `ψ₀(z) = ρ⁻³ Φ(ρ⁻¹ • (y - z))`
  let ψ₀ : Space → ℝ := fun z => ρ⁻¹ ^ 3 * scaledShift ρ Φ y z
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ :=
    contDiff_const.mul (scaledShift_contDiff ρ radialKernel_contDiff y)
  have hψ₀_supp : ∀ z, z ∉ closedBall y ((4 / 5) * ρ) → ψ₀ z = 0 := by
    intro z hz
    have h0 := scaledShift_zero_outside_closedBall hρ
      (fun w hw => radialKernel_zero_of_not_mem_closedBall hw) y z hz
    simp [ψ₀, Φ, h0]
  have hbi_eq : ∀ i : Fin 3, b s y i = ∫ z : Space, ψ₀ z * b s z i := by
    intro i
    have hbi_c2 : ContDiffOn ℝ 2 (fun z => b s z i) (ball 0 (2 * R)) :=
      (((contDiffOn_piLp 2).1 hb_smooth) i).of_le (by simp)
    exact hmvp radialKernel_contDiff (fun _ _ h => radialKernel_radial h)
      (fun _ h => radialKernel_zero_of_not_mem_ball h) radialKernel_integral_eq_one
      isOpen_ball hρ hcb_sub hbi_c2
      (fun z hz => pressureDrift_coord_lap_eq_zero hI hIsub hPh hPh_harm hs hz i)
  -- `L^p` norms of `ψ₀`, `lap ψ₀`, `dx ψ₀ j`
  have hρ_mul : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ.ne'
  have hψ₀_l32 :
      (∫ z : Space, |ψ₀ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) =
        (2 / R) * (∫ w : Space, |Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
    have h1 : (2 : ℝ) / 3 = 1 / ((3 : ℝ) / 2) := by norm_num
    rw [h1, scaledShift_lp_eq hρ (ρ⁻¹ ^ 3) (by norm_num : (0 : ℝ) < 3 / 2) Φ y]
    rw [abs_of_pos (pow_pos (inv_pos.2 hρ) 3)]
    have hpow : ρ ^ ((3 : ℝ) / ((3 : ℝ) / 2)) = ρ ^ 2 := by
      have : (3 : ℝ) / ((3 : ℝ) / 2) = ((2 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
    rw [hpow, ← h1]
    have halg : ρ⁻¹ ^ 3 * ρ ^ 2 = 2 / R := by
      calc
        ρ⁻¹ ^ 3 * ρ ^ 2 = ρ⁻¹ * (ρ⁻¹ * ρ) ^ 2 := by ring
        _ = 2 / R := by rw [hρ_mul, hρ_inv]; ring
    rw [halg]
  have hconst_dx : ∀ (c : ℝ) {Ψ : Space → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (j : Fin 3),
      dx (fun z => c * scaledShift ρ Ψ y z) j =
        fun z => (-c * ρ⁻¹) * scaledShift ρ (dx Ψ j) y z := by
    intro c Ψ hΨ j
    ext z
    change dx (fun w => c • scaledShift ρ Ψ y w) j z = _
    rw [dx_const_smul c (((scaledShift_contDiff ρ hΨ y).differentiable (by simp)).differentiableAt) j,
      scaledShift_dx ρ hΨ y j z, smul_eq_mul]
    ring
  have hconst_lap : ∀ (c : ℝ) {Ψ : Space → ℝ} (hΨ : ContDiff ℝ ∞ Ψ),
      lap (fun z => c * scaledShift ρ Ψ y z) =
        fun z => (c * ρ⁻¹ ^ 2) * scaledShift ρ (lap Ψ) y z := by
    intro c Ψ hΨ
    ext z
    have hsum_eq : lap (fun w => c * scaledShift ρ Ψ y w) z =
        ∑ j : Fin 3, (c * ρ⁻¹ ^ 2) * scaledShift ρ (dx (dx Ψ j) j) y z := by
      unfold lap
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdxΨ : ContDiff ℝ ∞ (dx Ψ j) :=
        ((ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff).comp
          (hΨ.fderiv_right (m := ∞) (by simp))
      rw [hconst_dx c hΨ j,
        congrFun (hconst_dx (-c * ρ⁻¹) hdxΨ j) z]
      ring
    rw [hsum_eq]
    simp only [scaledShift, lap, Finset.mul_sum]
  have hlap_ψ₀_l32 :
      (∫ z : Space, |lap ψ₀ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) =
        (8 / R ^ 3) * (∫ w : Space, |lap Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
    rw [show ψ₀ = fun z => ρ⁻¹ ^ 3 * scaledShift ρ Φ y z from rfl,
      hconst_lap (ρ⁻¹ ^ 3) radialKernel_contDiff]
    have h1 : (2 : ℝ) / 3 = 1 / ((3 : ℝ) / 2) := by norm_num
    rw [h1, scaledShift_lp_eq hρ (ρ⁻¹ ^ 3 * ρ⁻¹ ^ 2) (by norm_num : (0 : ℝ) < 3 / 2) (lap Φ) y]
    rw [abs_of_pos (mul_pos (pow_pos (inv_pos.2 hρ) 3) (pow_pos (inv_pos.2 hρ) 2))]
    have hpow : ρ ^ ((3 : ℝ) / ((3 : ℝ) / 2)) = ρ ^ 2 := by
      have : (3 : ℝ) / ((3 : ℝ) / 2) = ((2 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
    rw [hpow, ← h1]
    have halg : (ρ⁻¹ ^ 3 * ρ⁻¹ ^ 2) * ρ ^ 2 = 8 / R ^ 3 := by
      calc
        (ρ⁻¹ ^ 3 * ρ⁻¹ ^ 2) * ρ ^ 2 = ρ⁻¹ ^ 3 * (ρ⁻¹ * ρ) ^ 2 := by ring
        _ = 8 / R ^ 3 := by rw [hρ_mul, hρ_inv]; ring
    rw [halg]
  have hdx_ψ₀_l3 : ∀ j : Fin 3,
      (∫ z : Space, |dx ψ₀ j z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) =
        (8 / R ^ 3) * (∫ w : Space, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
    intro j
    rw [show ψ₀ = fun z => ρ⁻¹ ^ 3 * scaledShift ρ Φ y z from rfl,
      hconst_dx (ρ⁻¹ ^ 3) radialKernel_contDiff j,
      scaledShift_lp_eq hρ (-(ρ⁻¹ ^ 3) * ρ⁻¹) (by norm_num : (0 : ℝ) < 3) (dx Φ j) y]
    have habs : |-(ρ⁻¹ ^ 3) * ρ⁻¹| = ρ⁻¹ ^ 4 := by
      have hp : 0 < ρ⁻¹ := inv_pos.2 hρ
      have : -(ρ⁻¹ ^ 3) * ρ⁻¹ = -(ρ⁻¹ ^ 4) := by ring
      rw [this, abs_neg, abs_of_pos (pow_pos hp 4)]
    have hpow : ρ ^ ((3 : ℝ) / (3 : ℝ)) = ρ := by norm_num
    rw [habs, hpow]
    have halg : ρ⁻¹ ^ 4 * ρ = 8 / R ^ 3 := by
      calc
        ρ⁻¹ ^ 4 * ρ = ρ⁻¹ ^ 3 * (ρ⁻¹ * ρ) := by ring
        _ = 8 / R ^ 3 := by rw [hρ_mul, hρ_inv]; ring
    rw [halg]
  let K₀ : ℝ :=
    8 * (∫ w, |Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
    8 * (∫ w, |lap Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
    8 * (∑ j : Fin 3, (∫ w, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
    72 * cz.C_CZ * (∑ i : Fin 3, (∫ w, |dx Φ i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3))
  have hbi_bound : ∀ i : Fin 3,
      |b s y i| ≤ K₀ * (A / R + A / R ^ 3 + A ^ 2 / R ^ 3) := by
    intro i
    have htest := pressureDrift_test_integral_bound cz hΩ hI hR hA hsub hIsub sol hcrit hs hy
      hψ₀_cd hψ₀_supp i
    change |∫ z : Space, ψ₀ z * b s z i| ≤ _ at htest
    rw [← hbi_eq i, hψ₀_l32, hlap_ψ₀_l32] at htest
    simp_rw [hdx_ψ₀_l3] at htest
    have hnn_32 : ∀ f : Space → ℝ,
        0 ≤ (∫ w : Space, |f w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := fun f =>
      Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
    have hnn_3 : ∀ f : Space → ℝ,
        0 ≤ (∫ w : Space, |f w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := fun f =>
      Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
    have hi_le_sum : (∫ w : Space, |dx Φ i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) ≤
        ∑ l : Fin 3, (∫ w : Space, |dx Φ l w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
      Finset.single_le_sum (fun l _ => hnn_3 _) (Finset.mem_univ i)
    have hAR_nn : 0 ≤ A / R := div_nonneg hA hR.le
    have hAR3_nn : 0 ≤ A / R ^ 3 := div_nonneg hA (pow_nonneg hR.le 3)
    have hA2R3_nn : 0 ≤ A ^ 2 / R ^ 3 := div_nonneg (sq_nonneg A) (pow_nonneg hR.le 3)
    rw [← Finset.mul_sum] at htest
    have hrew :
        2 * (2 / R * (∫ w, |Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)) * A +
        8 / R ^ 3 * (∫ w, |lap Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A +
        8 / R ^ 3 * (∑ j : Fin 3, (∫ w, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * A ^ 2 +
        8 / R ^ 3 * (∫ w, |dx Φ i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * (9 * cz.C_CZ * A ^ 2)
        ≤
        (8 * (∫ w, |Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)) * (A / R) +
        (8 * (∫ w, |lap Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)) * (A / R ^ 3) +
        (8 * (∑ j : Fin 3, (∫ w, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
         72 * cz.C_CZ * (∑ l : Fin 3, (∫ w, |dx Φ l w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3))) *
          (A ^ 2 / R ^ 3) := by
      have hterm1 : 2 * (2 / R * (∫ w, |Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)) * A =
          4 * (∫ w, |Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * (A / R) := by ring
      have hterm2 : 8 / R ^ 3 * (∫ w, |lap Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A =
          8 * (∫ w, |lap Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * (A / R ^ 3) := by ring
      have hterm3 :
          8 / R ^ 3 * (∑ j : Fin 3, (∫ w, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * A ^ 2 =
          8 * (∑ j : Fin 3, (∫ w, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * (A ^ 2 / R ^ 3) := by
        ring
      have hterm4 :
          8 / R ^ 3 * (∫ w, |dx Φ i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * (9 * cz.C_CZ * A ^ 2) ≤
          72 * cz.C_CZ * (∑ l : Fin 3, (∫ w, |dx Φ l w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) *
            (A ^ 2 / R ^ 3) := by
        have h72 : 8 / R ^ 3 * (∫ w, |dx Φ i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) *
            (9 * cz.C_CZ * A ^ 2) =
            (72 * cz.C_CZ * (A ^ 2 / R ^ 3)) *
              (∫ w, |dx Φ i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by ring
        have h72' : 72 * cz.C_CZ * (∑ l : Fin 3, (∫ w, |dx Φ l w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) *
            (A ^ 2 / R ^ 3) =
            (72 * cz.C_CZ * (A ^ 2 / R ^ 3)) *
              (∑ l : Fin 3, (∫ w, |dx Φ l w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) := by ring
        rw [h72, h72']
        exact mul_le_mul_of_nonneg_left hi_le_sum (by nlinarith [cz.C_CZ_pos, hA2R3_nn])
      rw [hterm1, hterm2, hterm3]
      nlinarith [hnn_32 Φ, hAR_nn, hterm4]
    refine (htest.trans hrew).trans ?_
    dsimp [K₀]
    let c₁ : ℝ := 8 * (∫ w, |Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)
    let c₂ : ℝ := 8 * (∫ w, |lap Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)
    let c₃ : ℝ := 8 * (∑ j : Fin 3, (∫ w, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
      72 * cz.C_CZ * (∑ l : Fin 3, (∫ w, |dx Φ l w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3))
    have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; linarith [hnn_32 Φ]
    have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; linarith [hnn_32 (lap Φ)]
    have hc₃ : 0 ≤ c₃ := by
      dsimp [c₃]
      have hs3 : 0 ≤ ∑ j : Fin 3, (∫ w, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
        Finset.sum_nonneg fun j _ => hnn_3 _
      nlinarith [hs3, cz.C_CZ_pos]
    change c₁ * (A / R) + c₂ * (A / R ^ 3) + c₃ * (A ^ 2 / R ^ 3) ≤ _
    have hsum_c : 8 * (∫ w, |Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
        8 * (∫ w, |lap Φ w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
        8 * (∑ j : Fin 3, (∫ w, |dx Φ j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
        72 * cz.C_CZ * (∑ i : Fin 3, (∫ w, |dx Φ i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) =
        c₁ + c₂ + c₃ := by dsimp [c₁, c₂, c₃]; ring
    rw [hsum_c]
    nlinarith [hc₁, hc₂, hc₃, hAR_nn, hAR3_nn, hA2R3_nn]
  -- Part 2: Gradient bound `R * |dx (b s) k y i|` by differentiating the averaging kernel once more
  let K₁_k : Fin 3 → ℝ := fun k =>
    16 * (∫ w, |dx Φ k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
    16 * (∫ w, |lap (dx Φ k) w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
    16 * (∑ j : Fin 3, (∫ w, |dx (dx Φ k) j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
    144 * cz.C_CZ * (∑ i : Fin 3, (∫ w, |dx (dx Φ k) i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3))
  have hdxbi_bound : ∀ k i : Fin 3,
      R * |dx (b s) k y i| ≤ K₁_k k * (A / R + A / R ^ 3 + A ^ 2 / R ^ 3) := by
    intro k i
    let Φ_k : Space → ℝ := dx Φ k
    have hΦ_k_cd : ContDiff ℝ ∞ Φ_k :=
      ((ContinuousLinearMap.apply ℝ ℝ (direction k)).contDiff).comp
        (radialKernel_contDiff.fderiv_right (m := ∞) (by simp))
    have hΦ_k_supp : ∀ w, w ∉ closedBall (0 : Space) (4 / 5) → Φ_k w = 0 :=
      dx_zero_outside_closedBall (fun w hw => radialKernel_zero_of_not_mem_closedBall hw) k
    let ψ₁ : Space → ℝ := fun z => ρ⁻¹ ^ 4 * scaledShift ρ Φ_k y z
    have hψ₁_cd : ContDiff ℝ ∞ ψ₁ :=
      contDiff_const.mul (scaledShift_contDiff ρ hΦ_k_cd y)
    have hψ₁_supp : ∀ z, z ∉ closedBall y ((4 / 5) * ρ) → ψ₁ z = 0 := by
      intro z hz
      have h0 := scaledShift_zero_outside_closedBall hρ hΦ_k_supp y z hz
      simp [ψ₁, h0]
    -- Show `dx (b s) k y i = ∫ z, ψ₁ z * b s z i` via harmonicity of `dx (b s · i) k` + IBP!
    have hbi_smooth : ContDiffOn ℝ ∞ (fun z => b s z i) (ball 0 (2 * R)) :=
      ((contDiffOn_piLp 2).1 hb_smooth) i
    have hdxbi_eq : dx (b s) k y i = ∫ z : Space, ψ₁ z * b s z i := by
      have hy_B2R : y ∈ ball (0 : Space) (2 * R) := hcb_sub (mem_closedBall_self hρ.le)
      have hb_diff : DifferentiableAt ℝ (b s) y :=
        (hb_smooth.contDiffAt (isOpen_ball.mem_nhds hy_B2R)).differentiableAt (by simp)
      rw [dx_space_coord hb_diff k i]
      have hdxbi_smooth : ContDiffOn ℝ ∞ (dx (fun z => b s z i) k) (ball 0 (2 * R)) := by
        intro z hz
        have hzat := hbi_smooth.contDiffAt (isOpen_ball.mem_nhds hz)
        exact (((ContinuousLinearMap.apply ℝ ℝ (direction k)).contDiff.contDiffAt).comp z
          (hzat.fderiv_right (m := ∞) (by simp))).contDiffWithinAt
      have hdxbi_harm : ∀ z ∈ ball (0 : Space) (2 * R),
          lap (dx (fun w => b s w i) k) z = 0 :=
        dx_harmonic_of_harmonic isOpen_ball hbi_smooth
          (fun z hz => pressureDrift_coord_lap_eq_zero hI hIsub hPh hPh_harm hs hz i) k
      have hmvp_dx := hmvp radialKernel_contDiff (fun _ _ h => radialKernel_radial h)
        (fun _ h => radialKernel_zero_of_not_mem_ball h) radialKernel_integral_eq_one
        isOpen_ball hρ hcb_sub (hdxbi_smooth.of_le (by simp)) hdxbi_harm
      change dx (fun z => b s z i) k y = ∫ z : Space, ψ₀ z * dx (fun w => b s w i) k z at hmvp_dx
      have hψ₀_ball : ∀ z, z ∉ ball y ρ → ψ₀ z = 0 := by
        intro z hz
        refine hψ₀_supp z fun h => hz ?_
        rw [mem_closedBall] at h; rw [mem_ball]; linarith
      rw [hmvp_dx, integral_mul_dx_eq_neg_dx_mul isOpen_ball hρ hcb_sub
        (hψ₀_cd.of_le (by simp)) hψ₀_ball (hbi_smooth.of_le (by simp)) k]
      have hdx_ψ₀_k : dx ψ₀ k = fun z => -ψ₁ z := by
        rw [show ψ₀ = fun z => ρ⁻¹ ^ 3 * scaledShift ρ Φ y z from rfl,
          hconst_dx (ρ⁻¹ ^ 3) radialKernel_contDiff k]
        ext z
        dsimp [ψ₁, Φ_k]
        ring
      simp_rw [hdx_ψ₀_k, neg_mul, integral_neg, neg_neg]
    -- `L^p` norms of `ψ₁`, `lap ψ₁`, `dx ψ₁ j`
    have hψ₁_l32 :
        (∫ z : Space, |ψ₁ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) =
          (4 / R ^ 2) * (∫ w : Space, |Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
      have h1 : (2 : ℝ) / 3 = 1 / ((3 : ℝ) / 2) := by norm_num
      rw [h1, scaledShift_lp_eq hρ (ρ⁻¹ ^ 4) (by norm_num : (0 : ℝ) < 3 / 2) Φ_k y]
      rw [abs_of_pos (pow_pos (inv_pos.2 hρ) 4)]
      have hpow : ρ ^ ((3 : ℝ) / ((3 : ℝ) / 2)) = ρ ^ 2 := by
        have : (3 : ℝ) / ((3 : ℝ) / 2) = ((2 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [hpow, ← h1]
      have halg : ρ⁻¹ ^ 4 * ρ ^ 2 = 4 / R ^ 2 := by
        calc
          ρ⁻¹ ^ 4 * ρ ^ 2 = ρ⁻¹ ^ 2 * (ρ⁻¹ * ρ) ^ 2 := by ring
          _ = 4 / R ^ 2 := by rw [hρ_mul, hρ_inv]; ring
      rw [halg]
    have hlap_ψ₁_l32 :
        (∫ z : Space, |lap ψ₁ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) =
          (16 / R ^ 4) * (∫ w : Space, |lap Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
      rw [show ψ₁ = fun z => ρ⁻¹ ^ 4 * scaledShift ρ Φ_k y z from rfl,
        hconst_lap (ρ⁻¹ ^ 4) hΦ_k_cd]
      have h1 : (2 : ℝ) / 3 = 1 / ((3 : ℝ) / 2) := by norm_num
      rw [h1, scaledShift_lp_eq hρ (ρ⁻¹ ^ 4 * ρ⁻¹ ^ 2) (by norm_num : (0 : ℝ) < 3 / 2) (lap Φ_k) y]
      rw [abs_of_pos (mul_pos (pow_pos (inv_pos.2 hρ) 4) (pow_pos (inv_pos.2 hρ) 2))]
      have hpow : ρ ^ ((3 : ℝ) / ((3 : ℝ) / 2)) = ρ ^ 2 := by
        have : (3 : ℝ) / ((3 : ℝ) / 2) = ((2 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [hpow, ← h1]
      have halg : (ρ⁻¹ ^ 4 * ρ⁻¹ ^ 2) * ρ ^ 2 = 16 / R ^ 4 := by
        calc
          (ρ⁻¹ ^ 4 * ρ⁻¹ ^ 2) * ρ ^ 2 = ρ⁻¹ ^ 4 * (ρ⁻¹ * ρ) ^ 2 := by ring
          _ = 16 / R ^ 4 := by rw [hρ_mul, hρ_inv]; ring
      rw [halg]
    have hdx_ψ₁_l3 : ∀ j : Fin 3,
        (∫ z : Space, |dx ψ₁ j z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) =
          (16 / R ^ 4) * (∫ w : Space, |dx Φ_k j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
      intro j
      rw [show ψ₁ = fun z => ρ⁻¹ ^ 4 * scaledShift ρ Φ_k y z from rfl,
        hconst_dx (ρ⁻¹ ^ 4) hΦ_k_cd j,
        scaledShift_lp_eq hρ (-(ρ⁻¹ ^ 4) * ρ⁻¹) (by norm_num : (0 : ℝ) < 3) (dx Φ_k j) y]
      have habs : |-(ρ⁻¹ ^ 4) * ρ⁻¹| = ρ⁻¹ ^ 5 := by
        have hp : 0 < ρ⁻¹ := inv_pos.2 hρ
        have : -(ρ⁻¹ ^ 4) * ρ⁻¹ = -(ρ⁻¹ ^ 5) := by ring
        rw [this, abs_neg, abs_of_pos (pow_pos hp 5)]
      have hpow : ρ ^ ((3 : ℝ) / (3 : ℝ)) = ρ := by norm_num
      rw [habs, hpow]
      have halg : ρ⁻¹ ^ 5 * ρ = 16 / R ^ 4 := by
        calc
          ρ⁻¹ ^ 5 * ρ = ρ⁻¹ ^ 4 * (ρ⁻¹ * ρ) := by ring
          _ = 16 / R ^ 4 := by rw [hρ_mul, hρ_inv]; ring
      rw [halg]
    have htest := pressureDrift_test_integral_bound cz hΩ hI hR hA hsub hIsub sol hcrit hs hy
      hψ₁_cd hψ₁_supp i
    change |∫ z : Space, ψ₁ z * b s z i| ≤ _ at htest
    rw [← hdxbi_eq, hψ₁_l32, hlap_ψ₁_l32] at htest
    simp_rw [hdx_ψ₁_l3] at htest
    rw [← Finset.mul_sum] at htest
    have hmulR := mul_le_mul_of_nonneg_left htest hR.le
    have hnn_32 : ∀ f : Space → ℝ,
        0 ≤ (∫ w : Space, |f w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := fun f =>
      Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
    have hnn_3 : ∀ f : Space → ℝ,
        0 ≤ (∫ w : Space, |f w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := fun f =>
      Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
    have hi_le_sum : (∫ w : Space, |dx Φ_k i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) ≤
        ∑ l : Fin 3, (∫ w : Space, |dx Φ_k l w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
      Finset.single_le_sum (fun l _ => hnn_3 _) (Finset.mem_univ i)
    have hAR_nn : 0 ≤ A / R := div_nonneg hA hR.le
    have hAR3_nn : 0 ≤ A / R ^ 3 := div_nonneg hA (pow_nonneg hR.le 3)
    have hA2R3_nn : 0 ≤ A ^ 2 / R ^ 3 := div_nonneg (sq_nonneg A) (pow_nonneg hR.le 3)
    have hR1 : R * (4 / R ^ 2) = 4 / R := by field_simp [hR.ne']
    have hR3 : R * (16 / R ^ 4) = 16 / R ^ 3 := by field_simp [hR.ne']
    have hexpand :
        R * (2 * (4 / R ^ 2 * (∫ w, |Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)) * A +
          16 / R ^ 4 * (∫ w, |lap Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A +
          16 / R ^ 4 * (∑ j : Fin 3, (∫ w, |dx Φ_k j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * A ^ 2 +
          16 / R ^ 4 * (∫ w, |dx Φ_k i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * (9 * cz.C_CZ * A ^ 2))
        =
        8 * (∫ w, |Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * (A / R) +
        16 * (∫ w, |lap Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * (A / R ^ 3) +
        16 * (∑ j : Fin 3, (∫ w, |dx Φ_k j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * (A ^ 2 / R ^ 3) +
        (144 * cz.C_CZ * (A ^ 2 / R ^ 3)) *
          (∫ w, |dx Φ_k i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
      calc
        R * (2 * (4 / R ^ 2 * (∫ w, |Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)) * A +
          16 / R ^ 4 * (∫ w, |lap Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A +
          16 / R ^ 4 * (∑ j : Fin 3, (∫ w, |dx Φ_k j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * A ^ 2 +
          16 / R ^ 4 * (∫ w, |dx Φ_k i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * (9 * cz.C_CZ * A ^ 2))
            = 2 * (R * (4 / R ^ 2)) * (∫ w, |Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A +
              (R * (16 / R ^ 4)) * (∫ w, |lap Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A +
              (R * (16 / R ^ 4)) *
                (∑ j : Fin 3, (∫ w, |dx Φ_k j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * A ^ 2 +
              (R * (16 / R ^ 4)) *
                (∫ w, |dx Φ_k i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * (9 * cz.C_CZ * A ^ 2) := by ring
        _ = 8 * (∫ w, |Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * (A / R) +
            16 * (∫ w, |lap Φ_k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * (A / R ^ 3) +
            16 * (∑ j : Fin 3, (∫ w, |dx Φ_k j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * (A ^ 2 / R ^ 3) +
            (144 * cz.C_CZ * (A ^ 2 / R ^ 3)) *
              (∫ w, |dx Φ_k i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [hR1, hR3]; ring
    rw [hexpand] at hmulR
    have h4_le :
        (144 * cz.C_CZ * (A ^ 2 / R ^ 3)) * (∫ w, |dx Φ_k i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) ≤
        (144 * cz.C_CZ * (A ^ 2 / R ^ 3)) *
          (∑ l : Fin 3, (∫ w, |dx Φ_k l w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hi_le_sum (by nlinarith [cz.C_CZ_pos, hA2R3_nn])
    refine hmulR.trans ?_
    dsimp [K₁_k, Φ_k] at h4_le ⊢
    let d₁ : ℝ := 16 * (∫ w, |dx Φ k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)
    let d₂ : ℝ := 16 * (∫ w, |lap (dx Φ k) w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)
    let d₃ : ℝ := 16 * (∑ j : Fin 3, (∫ w, |dx (dx Φ k) j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
      144 * cz.C_CZ * (∑ l : Fin 3, (∫ w, |dx (dx Φ k) l w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3))
    have hd₁ : 0 ≤ d₁ := by dsimp [d₁]; linarith [hnn_32 (dx Φ k)]
    have hd₂ : 0 ≤ d₂ := by dsimp [d₂]; linarith [hnn_32 (lap (dx Φ k))]
    have hd₃ : 0 ≤ d₃ := by
      dsimp [d₃]
      have hs2 : 0 ≤ ∑ j : Fin 3, (∫ w, |dx (dx Φ k) j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
        Finset.sum_nonneg fun j _ => hnn_3 _
      nlinarith [hs2, cz.C_CZ_pos]
    have hstep1 :
        8 * (∫ w, |dx Φ k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * (A / R) +
        16 * (∫ w, |lap (dx Φ k) w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * (A / R ^ 3) +
        16 * (∑ j : Fin 3, (∫ w, |dx (dx Φ k) j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * (A ^ 2 / R ^ 3) +
        (144 * cz.C_CZ * (A ^ 2 / R ^ 3)) * (∫ w, |dx (dx Φ k) i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)
        ≤ d₁ * (A / R) + d₂ * (A / R ^ 3) + d₃ * (A ^ 2 / R ^ 3) := by
      dsimp [d₁, d₂, d₃]
      linarith only [mul_nonneg (hnn_32 (dx Φ k)) hAR_nn,h4_le]
    refine hstep1.trans ?_
    have hsum_d :
        16 * (∫ w, |dx Φ k w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
        16 * (∫ w, |lap (dx Φ k) w| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) +
        16 * (∑ j : Fin 3, (∫ w, |dx (dx Φ k) j w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) +
        144 * cz.C_CZ * (∑ i : Fin 3, (∫ w, |dx (dx Φ k) i w| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) =
        d₁ + d₂ + d₃ := by dsimp [d₁, d₂, d₃]; ring
    rw [hsum_d]
    nlinarith [hd₁, hd₂, hd₃, hAR_nn, hAR3_nn, hA2R3_nn]
  -- Part 3: Sum over components `i, k : Fin 3`
  let X : ℝ := A / R + A / R ^ 3 + A ^ 2 / R ^ 3
  have hX_nn : 0 ≤ X := by
    dsimp [X]
    positivity
  have hnorm_b : ‖b s y‖ ≤ (3 * K₀) * X := by
    calc
      ‖b s y‖ ≤ ∑ i : Fin 3, |b s y i| := space_norm_le_sum_abs (b s y)
      _ ≤ ∑ _i : Fin 3, K₀ * X := Finset.sum_le_sum fun i _ => hbi_bound i
      _ = (3 * K₀) * X := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hnorm_db : R * ‖fderiv ℝ (b s) y‖ ≤ (3 * ∑ k : Fin 3, K₁_k k) * X := by
    calc
      R * ‖fderiv ℝ (b s) y‖ ≤ R * (∑ k : Fin 3, ∑ i : Fin 3, |dx (b s) k y i|) :=
        mul_le_mul_of_nonneg_left opNorm_fderiv_le_sum_dx hR.le
      _ = ∑ k : Fin 3, ∑ i : Fin 3, R * |dx (b s) k y i| := by
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin 3, ∑ _i : Fin 3, K₁_k k * X :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hdxbi_bound k i
      _ = (3 * ∑ k : Fin 3, K₁_k k) * X := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        norm_num
  have hconst_eq : harmonicDriftConst cz = 1 + 3 * (K₀ + ∑ k : Fin 3, K₁_k k) := rfl
  rw [hconst_eq]
  nlinarith

/-- Scale-uniform harmonic pressure correction estimate (6.1):
on `B_R × [-1, 0]` (for `R ≥ 1`, `A ≥ 0`),
`‖b(s, y)‖ + R ‖D b(s)(y)‖ ≤ C (A / R + A² / R³)` with universal `C > 0` independent of `R, A`. -/
theorem pressureDrift_harmonic_bound
    (cz : CalderonZygmundDoubleRiesz) (hmvp : HarmonicRadialMeanValue)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R A : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hsub : closedBall 0 (2 * R) ⊆ Ω) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (sol : Solution U P Ω I)
    (hcrit : critical U (ball 0 (2 * R)) (Icc (-1 : ℝ) 0) A)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 R) :
    let P₀ := localRieszPressure cz R U
    let b := pressureDrift (harmonicPressure P P₀)
    ‖b s y‖ + R * ‖fderiv ℝ (b s) y‖ ≤
      (2 * harmonicDriftConst cz) * (A / R + A ^ 2 / R ^ 3) := by
  intro P₀ b
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hraw := pressureDrift_harmonic_bound_raw cz hmvp hΩ hI hR_pos hA hsub hIsub sol hcrit hs hy
  change ‖b s y‖ + R * ‖fderiv ℝ (b s) y‖ ≤ _ at hraw
  have hR_le_R3 : R ≤ R ^ 3 := by
    simpa using pow_le_pow_right₀ hR (by norm_num : 1 ≤ 3)
  have hAR3_le : A / R ^ 3 ≤ A / R :=
    div_le_div_of_nonneg_left hA hR_pos hR_le_R3
  have hA2R3_nn : 0 ≤ A ^ 2 / R ^ 3 := div_nonneg (sq_nonneg A) (pow_nonneg hR_pos.le 3)
  have hC_pos := harmonicDriftConst_pos cz
  nlinarith

/-- Pointwise directional-derivative form of (6.1): for every `k : Fin 3`,
`‖b(s, y)‖ + R ‖dx (b s) k y‖ ≤ C (A / R + A² / R³)` on `B_R × [-1, 0]`. -/
theorem pressureDrift_harmonic_bound_dx
    (cz : CalderonZygmundDoubleRiesz) (hmvp : HarmonicRadialMeanValue)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R A : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hsub : closedBall 0 (2 * R) ⊆ Ω) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (sol : Solution U P Ω I)
    (hcrit : critical U (ball 0 (2 * R)) (Icc (-1 : ℝ) 0) A)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 R) (k : Fin 3) :
    let P₀ := localRieszPressure cz R U
    let b := pressureDrift (harmonicPressure P P₀)
    ‖b s y‖ + R * ‖dx (b s) k y‖ ≤
      (2 * harmonicDriftConst cz) * (A / R + A ^ 2 / R ^ 3) := by
  intro P₀ b
  have hdx_le : ‖dx (b s) k y‖ ≤ ‖fderiv ℝ (b s) y‖ := by
    simpa [dx, norm_direction] using (fderiv ℝ (b s) y).le_opNorm (direction k)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hmain := pressureDrift_harmonic_bound cz hmvp hΩ hI hR hA hsub hIsub sol hcrit hs hy
  change ‖b s y‖ + R * ‖fderiv ℝ (b s) y‖ ≤ _ at hmain
  nlinarith [mul_le_mul_of_nonneg_left hdx_le hR_pos.le]

end CriticalFlow.PressureAnalysis
