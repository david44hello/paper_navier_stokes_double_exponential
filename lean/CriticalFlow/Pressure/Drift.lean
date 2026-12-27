-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Pressure.Bound

@[expose] public section
noncomputable section

namespace CriticalFlow.PressureAnalysis

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Interval Pointwise

/-! ### Downstream `L^3(B_R)` bound on `V` and `L^6` drift bounds -/

/-- Critical `L^∞_t L^3_x(B_R)` bound on the corrected velocity `V = U + b` when `R ≥ A ≥ 1`
: `‖V‖_{L^∞ L^3(B_R)} ≤ C A`. -/
theorem correctedVelocity_critical_on_ball
    (cz : CalderonZygmundDoubleRiesz) (hmvp : HarmonicRadialMeanValue)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R A : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hA : 1 ≤ A) (hRA : A ≤ R)
    (hsub : closedBall 0 (2 * R) ⊆ Ω) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (sol : Solution U P Ω I)
    (hcrit : critical U (ball 0 (2 * R)) (Icc (-1 : ℝ) 0) A) :
    let P₀ := localRieszPressure cz R U
    let b := pressureDrift (harmonicPressure P P₀)
    let V := correctedVelocity U b
    let C_V : ℝ := 2 + 8 * harmonicDriftConst cz * (Real.pi * 4 / 3)
    critical V (ball 0 R) (Icc (-1 : ℝ) 0) (C_V * A) := by
  intro P₀ b V C_V s hs
  have hR1 : 1 ≤ R := hA.trans hRA
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA
  have hBR_sub : ball (0 : Space) R ⊆ ball (0 : Space) (2 * R) :=
    ball_subset_ball (by linarith)
  have hB2R_sub : ball (0 : Space) (2 * R) ⊆ Ω := ball_subset_closedBall.trans hsub
  obtain ⟨hintU_2R, hmassU_2R⟩ := hcrit s hs
  have hintU_R : IntegrableOn (fun y => ‖U s y‖ ^ 3) (ball 0 R) volume :=
    hintU_2R.mono_set hBR_sub
  let C₀ : ℝ := 2 * harmonicDriftConst cz
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; linarith [harmonicDriftConst_pos cz]
  -- On `B_R`, `‖b s y‖ ≤ 2 * C₀ * A / R`
  have hb_sup : ∀ y ∈ ball (0 : Space) R, ‖b s y‖ ≤ (2 * C₀ * A) / R := by
    intro y hy
    have hb := pressureDrift_harmonic_bound cz hmvp hΩ hI hR1 hA_nn hsub hIsub sol hcrit hs hy
    change ‖b s y‖ + R * ‖fderiv ℝ (b s) y‖ ≤ C₀ * (A / R + A ^ 2 / R ^ 3) at hb
    have hnn_db : 0 ≤ R * ‖fderiv ℝ (b s) y‖ := mul_nonneg hR_pos.le (norm_nonneg _)
    have hA2R3 : A ^ 2 / R ^ 3 ≤ A / R := by
      have h1 : A ^ 2 ≤ A * R ^ 2 := by
        have hR2 : R ≤ R ^ 2 := by nlinarith
        have hAR : A ≤ R ^ 2 := hRA.trans hR2
        nlinarith
      rw [div_le_div_iff₀ (pow_pos hR_pos 3) hR_pos]
      nlinarith
    have hle : C₀ * (A / R + A ^ 2 / R ^ 3) ≤ (2 * C₀ * A) / R := by
      have : C₀ * (A / R + A / R) = (2 * C₀ * A) / R := by ring
      nlinarith
    linarith
  -- Continuity of `V s` and `b s` on `ball 0 R`
  have hPh : smooth (harmonicPressure P P₀) (ball 0 (2 * R)) I :=
    harmonicPressure_smooth cz hΩ hI hR_pos hsub sol
  have hb_cont : ContinuousOn (b s) (ball 0 R) :=
    ((pressureDrift_contDiffOn hI hIsub hPh hs).continuousOn).mono hBR_sub
  have hU_cont : ContinuousOn (U s) (ball 0 R) := fun y hy =>
    ((smooth_slice_contDiffAt hΩ hI sol.velocity
      (hIsub hs) (hB2R_sub (hBR_sub hy))).continuousAt).continuousWithinAt
  have hV_cont : ContinuousOn (V s) (ball 0 R) := hU_cont.add hb_cont
  -- Pointwise cube inequality `‖U + b‖³ ≤ 4 (‖U‖³ + ‖b‖³)`
  have hV_cube_le : ∀ y ∈ ball (0 : Space) R,
      ‖V s y‖ ^ 3 ≤ 4 * ‖U s y‖ ^ 3 + 4 * ((2 * C₀ * A) / R) ^ 3 := by
    intro y hy
    have htri : ‖V s y‖ ≤ ‖U s y‖ + ‖b s y‖ := norm_add_le (U s y) (b s y)
    have hb_y := hb_sup y hy
    have hsum_cube : (‖U s y‖ + ‖b s y‖) ^ 3 ≤ 4 * (‖U s y‖ ^ 3 + ‖b s y‖ ^ 3) := by
      nlinarith [sq_nonneg (‖U s y‖ - ‖b s y‖), norm_nonneg (U s y), norm_nonneg (b s y)]
    have hb_cube : ‖b s y‖ ^ 3 ≤ ((2 * C₀ * A) / R) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hb_y 3
    have hV_pow : ‖V s y‖ ^ 3 ≤ (‖U s y‖ + ‖b s y‖) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 3
    linarith
  have hconst_int : IntegrableOn (fun _ : Space => 4 * ((2 * C₀ * A) / R) ^ 3) (ball 0 R) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hdom_int : IntegrableOn (fun y => 4 * ‖U s y‖ ^ 3 + 4 * ((2 * C₀ * A) / R) ^ 3)
      (ball 0 R) volume :=
    (Integrable.const_mul hintU_R 4).add hconst_int
  have hV_int : IntegrableOn (fun y => ‖V s y‖ ^ 3) (ball 0 R) volume := by
    refine hdom_int.mono' ((hV_cont.norm.pow 3).aestronglyMeasurable measurableSet_ball) ?_
    rw [ae_restrict_iff' measurableSet_ball]
    exact Eventually.of_forall fun y hy => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
      exact hV_cube_le y hy
  refine ⟨hV_int, ?_⟩
  have hint_le : cubeMass (V s) (ball 0 R) ≤
      (4 * ∫ y in ball 0 R, ‖U s y‖ ^ 3) +
      (4 * ((2 * C₀ * A) / R) ^ 3) * volume.real (ball (0 : Space) R) := by
    dsimp [cubeMass]
    calc
      (∫ y in ball 0 R, ‖V s y‖ ^ 3) ≤
          ∫ y in ball 0 R, (4 * ‖U s y‖ ^ 3 + 4 * ((2 * C₀ * A) / R) ^ 3) :=
        setIntegral_mono_on hV_int hdom_int measurableSet_ball hV_cube_le
      _ = (4 * ∫ y in ball 0 R, ‖U s y‖ ^ 3) +
          (∫ _y in ball (0 : Space) R, 4 * ((2 * C₀ * A) / R) ^ 3) := by
        rw [integral_add (Integrable.const_mul hintU_R 4) hconst_int,
          MeasureTheory.integral_const_mul]
      _ = (4 * ∫ y in ball 0 R, ‖U s y‖ ^ 3) +
          (4 * ((2 * C₀ * A) / R) ^ 3) * volume.real (ball (0 : Space) R) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real _)]
  have hvol : volume.real (ball (0 : Space) R) = R ^ 3 * (Real.pi * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR_pos.le,
      ENNReal.toReal_ofReal (by positivity)]
  have hU_mono : (∫ y in ball 0 R, ‖U s y‖ ^ 3) ≤ A ^ 3 :=
    (setIntegral_mono_set hintU_2R (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hBR_sub)).trans hmassU_2R
  rw [hvol] at hint_le
  have hcancel : (4 * ((2 * C₀ * A) / R) ^ 3) * (R ^ 3 * (Real.pi * 4 / 3)) =
      32 * C₀ ^ 3 * (Real.pi * 4 / 3) * A ^ 3 := by
    have hR3_ne : R ^ 3 ≠ 0 := pow_ne_zero 3 hR_pos.ne'
    calc
      (4 * ((2 * C₀ * A) / R) ^ 3) * (R ^ 3 * (Real.pi * 4 / 3))
          = 32 * C₀ ^ 3 * (Real.pi * 4 / 3) * A ^ 3 * ((1 / R) ^ 3 * R ^ 3) := by ring
      _ = 32 * C₀ ^ 3 * (Real.pi * 4 / 3) * A ^ 3 := by
        rw [one_div_pow, one_div, inv_mul_cancel₀ hR3_ne, mul_one]
  rw [hcancel] at hint_le
  have hpi_gt : 1 ≤ Real.pi * 4 / 3 := by
    have := Real.two_le_pi
    linarith
  have hcoeff : 4 + 32 * C₀ ^ 3 * (Real.pi * 4 / 3) ≤ C_V ^ 3 := by
    dsimp [C_V, C₀]
    have hHD := harmonicDriftConst_pos cz
    have hv3 : Real.pi * 4 / 3 ≤ (Real.pi * 4 / 3) ^ 3 := by
      simpa using pow_le_pow_right₀ hpi_gt (by norm_num : 1 ≤ 3)
    let w : ℝ := harmonicDriftConst cz * (Real.pi * 4 / 3)
    have hw_pos : 0 < w := mul_pos hHD (lt_of_lt_of_le zero_lt_one hpi_gt)
    have h1 : 32 * (2 * harmonicDriftConst cz) ^ 3 * (Real.pi * 4 / 3) ≤ 512 * w ^ 3 := by
      calc
        32 * (2 * harmonicDriftConst cz) ^ 3 * (Real.pi * 4 / 3)
            = 256 * (harmonicDriftConst cz) ^ 3 * (Real.pi * 4 / 3) := by ring
        _ ≤ 256 * (harmonicDriftConst cz) ^ 3 * (Real.pi * 4 / 3) ^ 3 :=
          mul_le_mul_of_nonneg_left hv3 (by positivity)
        _ = 256 * w ^ 3 := by dsimp [w]; ring
        _ ≤ 512 * w ^ 3 := by
          have hw3 : 0 ≤ w ^ 3 := pow_nonneg hw_pos.le 3
          linarith
    have h2 : 4 + 512 * w ^ 3 ≤ (2 + 8 * w) ^ 3 := by
      have hexp : (2 + 8 * w) ^ 3 = 8 + 96 * w + 384 * w ^ 2 + 512 * w ^ 3 := by ring
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      linarith
    rw [mul_assoc 8]
    change 4 + 32 * (2 * harmonicDriftConst cz) ^ 3 * (Real.pi * 4 / 3) ≤ (2 + 8 * w) ^ 3
    linarith
  calc
    cubeMass (V s) (ball 0 R)
        ≤ (4 * ∫ y in ball 0 R, ‖U s y‖ ^ 3) + 32 * C₀ ^ 3 * (Real.pi * 4 / 3) * A ^ 3 :=
      hint_le
    _ ≤ 4 * A ^ 3 + 32 * C₀ ^ 3 * (Real.pi * 4 / 3) * A ^ 3 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hU_mono (by norm_num : (0:ℝ) ≤ 4)) _
    _ = (4 + 32 * C₀ ^ 3 * (Real.pi * 4 / 3)) * A ^ 3 := by ring
    _ ≤ C_V ^ 3 * A ^ 3 := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hA_nn 3)
    _ = (C_V * A) ^ 3 := by ring

/-- Scaled parabolic `L^6(Q_ρ)` bound on the drift `-b` on any backward cylinder
`Q_ρ = B_ρ(y₀) × (s₀ - ρ², s₀] ⊆ B_R × [-1, 0]`:
the scaled `L^6` norm `ρ^{1/6} ‖-b‖_{L^6(Q_ρ)}` is bounded by `C ρ A / R` for `R ≥ A ≥ 1`. -/
theorem pressureDrift_scaled_l6_cylinder_bound
    (cz : CalderonZygmundDoubleRiesz) (hmvp : HarmonicRadialMeanValue)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R A : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hA : 1 ≤ A) (hRA : A ≤ R)
    (hsub : closedBall 0 (2 * R) ⊆ Ω) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (sol : Solution U P Ω I)
    (hcrit : critical U (ball 0 (2 * R)) (Icc (-1 : ℝ) 0) A)
    {y₀ : Space} {s₀ ρ : ℝ} (hρ : 0 < ρ)
    (hBρ : ball y₀ ρ ⊆ ball 0 R) (hIρ : Ioc (s₀ - ρ ^ 2) s₀ ⊆ Icc (-1 : ℝ) 0) :
    let P₀ := localRieszPressure cz R U
    let b := pressureDrift (harmonicPressure P P₀)
    let C_drift : ℝ := 4 * harmonicDriftConst cz * (Real.pi * 4 / 3 + 1)
    ρ ^ ((1 : ℝ) / 6) *
      (∫ s in Ioc (s₀ - ρ ^ 2) s₀, ∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
      C_drift * ρ * A / R := by
  intro P₀ b C_drift
  have hR1 : 1 ≤ R := hA.trans hRA
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA
  let C₀ : ℝ := 2 * harmonicDriftConst cz
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; linarith [harmonicDriftConst_pos cz]
  let M : ℝ := (2 * C₀ * A) / R
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hb_sup : ∀ s ∈ Ioc (s₀ - ρ ^ 2) s₀, ∀ y ∈ ball y₀ ρ, ‖-b s y‖ ≤ M := by
    intro s hs y hy
    rw [norm_neg]
    have hb := pressureDrift_harmonic_bound cz hmvp hΩ hI hR1 hA_nn hsub hIsub sol hcrit
      (hIρ hs) (hBρ hy)
    change ‖b s y‖ + R * ‖fderiv ℝ (b s) y‖ ≤ C₀ * (A / R + A ^ 2 / R ^ 3) at hb
    have hnn_db : 0 ≤ R * ‖fderiv ℝ (b s) y‖ := mul_nonneg hR_pos.le (norm_nonneg _)
    have hA2R3 : A ^ 2 / R ^ 3 ≤ A / R := by
      rw [div_le_div_iff₀ (pow_pos hR_pos 3) hR_pos]
      have hAR3 : A * R ≤ R ^ 3 := by
        calc
          A * R ≤ R * R := mul_le_mul_of_nonneg_right hRA hR_pos.le
          _ = R ^ 2 := (sq R).symm
          _ ≤ R ^ 3 := pow_le_pow_right₀ hR1 (by norm_num)
      calc
        A ^ 2 * R = A * (A * R) := by ring
        _ ≤ A * R ^ 3 := mul_le_mul_of_nonneg_left hAR3 hA_nn
    have hle : C₀ * (A / R + A ^ 2 / R ^ 3) ≤ M := by
      dsimp [M]
      calc
        C₀ * (A / R + A ^ 2 / R ^ 3) ≤ C₀ * (A / R + A / R) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hA2R3 (A / R)) hC₀_pos.le
        _ = (2 * C₀ * A) / R := by ring
    linarith
  have hPh : smooth (harmonicPressure P P₀) (ball 0 (2 * R)) I :=
    harmonicPressure_smooth cz hΩ hI hR_pos hsub sol
  have hBR_sub : ball (0 : Space) R ⊆ ball (0 : Space) (2 * R) :=
    ball_subset_ball (by linarith)
  have hslice_le : ∀ s ∈ Ioc (s₀ - ρ ^ 2) s₀,
      (∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6) ≤ M ^ 6 * (ρ ^ 3 * (Real.pi * 4 / 3)) := by
    intro s hs
    have hb_cont : ContinuousOn (fun y => ‖-b s y‖ ^ 6) (ball y₀ ρ) := by
      have hc := ((pressureDrift_contDiffOn hI hIsub hPh (hIρ hs)).continuousOn).mono
        (hBρ.trans hBR_sub)
      exact hc.neg.norm.pow 6
    have hint : IntegrableOn (fun y => ‖-b s y‖ ^ 6) (ball y₀ ρ) volume := by
      refine (integrableOn_const measure_ball_lt_top.ne (C := M ^ 6)).mono'
        (hb_cont.aestronglyMeasurable measurableSet_ball) ?_
      rw [ae_restrict_iff' measurableSet_ball]
      exact Eventually.of_forall fun y hy => by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 6)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb_sup s hs y hy) 6
    calc
      (∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6) ≤ ∫ _y in ball y₀ ρ, M ^ 6 :=
        setIntegral_mono_on hint (integrableOn_const measure_ball_lt_top.ne)
          measurableSet_ball fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hb_sup s hs y hy) 6
      _ = M ^ 6 * volume.real (ball y₀ ρ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = M ^ 6 * (ρ ^ 3 * (Real.pi * 4 / 3)) := by
        rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le,
          ENNReal.toReal_ofReal (by positivity)]
  have htime_le :
      (∫ s in Ioc (s₀ - ρ ^ 2) s₀, ∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6) ≤
        M ^ 6 * ρ ^ 5 * (Real.pi * 4 / 3) := by
    by_cases hInt : IntegrableOn (fun s => ∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6)
        (Ioc (s₀ - ρ ^ 2) s₀) volume
    · have hconst_t : IntegrableOn (fun _ : ℝ => M ^ 6 * (ρ ^ 3 * (Real.pi * 4 / 3)))
          (Ioc (s₀ - ρ ^ 2) s₀) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      calc
        (∫ s in Ioc (s₀ - ρ ^ 2) s₀, ∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6) ≤
            ∫ _s in Ioc (s₀ - ρ ^ 2) s₀, M ^ 6 * (ρ ^ 3 * (Real.pi * 4 / 3)) :=
          setIntegral_mono_on hInt hconst_t measurableSet_Ioc hslice_le
        _ = volume.real (Ioc (s₀ - ρ ^ 2) s₀) * (M ^ 6 * (ρ ^ 3 * (Real.pi * 4 / 3))) := by
          rw [setIntegral_const, smul_eq_mul]
        _ = M ^ 6 * ρ ^ 5 * (Real.pi * 4 / 3) := by
          rw [Measure.real, Real.volume_Ioc, sub_sub_cancel,
            ENNReal.toReal_ofReal (sq_nonneg ρ)]
          ring
    · rw [integral_undef hInt]
      have := Real.pi_pos
      positivity
  have hnn_double :
      0 ≤ ∫ s in Ioc (s₀ - ρ ^ 2) s₀, ∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6 :=
    setIntegral_nonneg measurableSet_Ioc fun s _ =>
      setIntegral_nonneg measurableSet_ball fun y _ => pow_nonneg (norm_nonneg _) 6
  have hrpow_le :
      (∫ s in Ioc (s₀ - ρ ^ 2) s₀, ∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
        M * ρ ^ ((5 : ℝ) / 6) * (Real.pi * 4 / 3 + 1) := by
    have hv_le : (Real.pi * 4 / 3) ≤ (Real.pi * 4 / 3 + 1) ^ 6 := by
      have h1 : 1 ≤ Real.pi * 4 / 3 + 1 := by have := Real.pi_pos; linarith
      calc
        Real.pi * 4 / 3 ≤ (Real.pi * 4 / 3 + 1) ^ 1 := by rw [pow_one]; linarith
        _ ≤ (Real.pi * 4 / 3 + 1) ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
    have h6 : M ^ 6 * ρ ^ 5 * (Real.pi * 4 / 3) ≤
        M ^ 6 * ρ ^ 5 * (Real.pi * 4 / 3 + 1) ^ 6 :=
      mul_le_mul_of_nonneg_left hv_le (mul_nonneg (pow_nonneg hM_nn 6) (pow_nonneg hρ.le 5))
    calc
      (∫ s in Ioc (s₀ - ρ ^ 2) s₀, ∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6) ^ ((1 : ℝ) / 6)
          ≤ (M ^ 6 * ρ ^ 5 * (Real.pi * 4 / 3 + 1) ^ 6) ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow hnn_double (htime_le.trans h6) (by norm_num)
      _ = M * ρ ^ ((5 : ℝ) / 6) * (Real.pi * 4 / 3 + 1) := by
        have hpi_nn : 0 ≤ Real.pi * 4 / 3 + 1 := by have := Real.pi_pos; positivity
        rw [Real.mul_rpow (mul_nonneg (pow_nonneg hM_nn 6) (pow_nonneg hρ.le 5))
            (pow_nonneg hpi_nn 6),
          Real.mul_rpow (pow_nonneg hM_nn 6) (pow_nonneg hρ.le 5),
          ← Real.rpow_natCast M 6, ← Real.rpow_mul hM_nn,
          ← Real.rpow_natCast ρ 5, ← Real.rpow_mul hρ.le,
          ← Real.rpow_natCast (Real.pi * 4 / 3 + 1) 6, ← Real.rpow_mul hpi_nn]
        norm_num
  calc
    ρ ^ ((1 : ℝ) / 6) *
        (∫ s in Ioc (s₀ - ρ ^ 2) s₀, ∫ y in ball y₀ ρ, ‖-b s y‖ ^ 6) ^ ((1 : ℝ) / 6)
        ≤ ρ ^ ((1 : ℝ) / 6) * (M * ρ ^ ((5 : ℝ) / 6) * (Real.pi * 4 / 3 + 1)) :=
      mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hρ.le _)
    _ = M * (ρ ^ ((1 : ℝ) / 6) * ρ ^ ((5 : ℝ) / 6)) * (Real.pi * 4 / 3 + 1) := by ring
    _ = M * ρ * (Real.pi * 4 / 3 + 1) := by
      rw [← Real.rpow_add hρ]
      norm_num
    _ = C_drift * ρ * A / R := by
      dsimp [M, C₀, C_drift]
      ring

end CriticalFlow.PressureAnalysis
