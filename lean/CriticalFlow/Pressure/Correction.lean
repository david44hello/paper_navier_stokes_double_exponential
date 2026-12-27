-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Pressure.ScalingPDE

@[expose] public section
noncomputable section

namespace CriticalFlow.PressureAnalysis

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Interval Pointwise

/-! ## Section 3: Calderón–Zygmund pressure decomposition, drift `b`, and corrected velocity `V` -/

/-- The local Riesz pressure `P₀` on `B_{2R}` defined as the double Riesz transform of
`U ⊗ U` restricted to `B_{2R}` and extended by zero. -/
def localRieszPressure (cz : CalderonZygmundDoubleRiesz) (R : ℝ) (U : Velocity) : Pressure :=
  fun s y => cz.op (ball 0 (2 * R)) (outerTensor (U s) (U s)) y

/-- The harmonic residual pressure `Ph = P - P₀`. -/
def harmonicPressure (P P₀ : Pressure) : Pressure :=
  fun s y => P s y - P₀ s y

/-- The integrated harmonic pressure gradient `b(s, y) = ∫_{-1}^s ∇ Ph(σ, y) dσ`
. -/
def pressureDrift (Ph : Pressure) : Velocity :=
  fun s y => ∫ σ in (-1 : ℝ)..s, grad (Ph σ) y

/-- The corrected velocity `V = U + b`. -/
def correctedVelocity (U b : Velocity) : Velocity :=
  fun s y => U s y + b s y

/-- The modified pressure `P₀ + |b|² / 2` in the drift `-b` system. -/
def modifiedPressure (P₀ : Pressure) (b : Velocity) : Pressure :=
  fun s y => P₀ s y + ‖b s y‖ ^ 2 / 2

lemma localRieszPressure_smooth (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hsub : closedBall 0 (2 * R) ⊆ Ω)
    (hU : smooth U Ω I) :
    smooth (localRieszPressure cz R U) (ball 0 (2 * R)) I := by
  refine cz.smooth_interior hΩ hI (by linarith) hsub ?_
  intro i j
  exact smooth_mul (smooth_coord hU i) (smooth_coord hU j)

lemma localRieszPressure_lap (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hsub : closedBall 0 (2 * R) ⊆ Ω)
    (hU : smooth U Ω I) {s : ℝ} {y : Space} (hs : s ∈ I) (hy : y ∈ ball 0 (2 * R)) :
    lap (localRieszPressure cz R U s) y =
      -∑ i : Fin 3, ∑ j : Fin 3, dx (dx (fun z => U s z i * U s z j) j) i y := by
  refine cz.lap_eq hΩ (by linarith) hsub (fun i j => ?_) y hy
  intro z hz
  exact ((smooth_slice_contDiffAt hΩ hI (smooth_mul (smooth_coord hU i) (smooth_coord hU j))
    hs hz)).contDiffWithinAt

lemma coord_le_norm (v : Space) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have h1 : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have h2 : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by simpa [sq_abs] using h1
  nlinarith [abs_nonneg (v i), norm_nonneg v]

lemma outerTensor_rpow_le_cube (v : Space) (i j : Fin 3) :
    |v i * v j| ^ ((3 : ℝ) / 2) ≤ ‖v‖ ^ 3 := by
  have hprod : |v i * v j| ≤ ‖v‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (coord_le_norm v i) (coord_le_norm v j) (abs_nonneg _) (norm_nonneg _)
  calc
    |v i * v j| ^ ((3 : ℝ) / 2) ≤ (‖v‖ ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (abs_nonneg _) hprod (by norm_num)
    _ = ‖v‖ ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := by
      rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg v)]
      push_cast
      rfl
    _ = ‖v‖ ^ 3 := by
      norm_num

/-- `L^∞_t L^{3/2}_x` Calderón–Zygmund estimate on `P₀`:
`‖P₀(s)‖_{L^{3/2}(ℝ³)} ≤ 9 C_{CZ} A²` for `s ∈ [-1, 0]`. -/
theorem localRieszPressure_l3_2_bound (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {Ω : Set Space} {I : Set ℝ} {R A : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hsub : closedBall 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (hU : smooth U Ω I)
    (hcrit : critical U (ball 0 (2 * R)) (Icc (-1 : ℝ) 0) A)
    (hA : 0 ≤ A) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    Integrable (fun z => |localRieszPressure cz R U s z| ^ ((3 : ℝ) / 2)) volume ∧
      (∫ z, |localRieszPressure cz R U s z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤
        9 * cz.C_CZ * A ^ 2 := by
  obtain ⟨hintU, hmassU⟩ := hcrit s hs
  have hball_sub : ball 0 (2 * R) ⊆ Ω := ball_subset_closedBall.trans hsub
  have hU_cont : ContinuousOn (U s) (ball 0 (2 * R)) := by
    intro z hz
    exact ((smooth_slice_contDiffAt hΩ hI hU (hIsub hs) (hball_sub hz)).continuousAt).continuousWithinAt
  have ht : ∀ i j : Fin 3, ContinuousOn
      (fun z => outerTensor (U s) (U s) z i j) (ball 0 (2 * R)) := by
    intro i j
    exact ((EuclideanSpace.proj i).continuous.comp_continuousOn hU_cont).mul
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hU_cont)
  have hint_ij : ∀ i j : Fin 3,
      IntegrableOn (fun z => |outerTensor (U s) (U s) z i j| ^ ((3 : ℝ) / 2))
        (ball 0 (2 * R)) volume := by
    intro i j
    have hcont_ij : ContinuousOn
        (fun z => |outerTensor (U s) (U s) z i j| ^ ((3 : ℝ) / 2)) (ball 0 (2 * R)) := by
      exact (ht i j).abs.rpow_const fun _ _ => Or.inr (by norm_num)
    refine hintU.mono' (hcont_ij.aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact outerTensor_rpow_le_cube (U s z) i j
  obtain ⟨hintP₀, hboundP₀⟩ :=
    cz.lp_bound (ball 0 (2 * R)) (outerTensor (U s) (U s)) measurableSet_ball
      (fun i j => (ht i j).aestronglyMeasurable measurableSet_ball) hint_ij
  refine ⟨hintP₀, hboundP₀.trans ?_⟩
  have hij_le : ∀ i j : Fin 3,
      (∫ z in ball 0 (2 * R), |outerTensor (U s) (U s) z i j| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤
        A ^ 2 := by
    intro i j
    have h1 : ∫ z in ball 0 (2 * R), |outerTensor (U s) (U s) z i j| ^ ((3 : ℝ) / 2) ≤ A ^ 3 := by
      refine (setIntegral_mono_on (hint_ij i j) hintU measurableSet_ball fun z _ =>
        outerTensor_rpow_le_cube (U s z) i j).trans hmassU
    have hnn : 0 ≤ ∫ z in ball 0 (2 * R), |outerTensor (U s) (U s) z i j| ^ ((3 : ℝ) / 2) :=
      setIntegral_nonneg measurableSet_ball fun z _ => Real.rpow_nonneg (abs_nonneg _) _
    calc
      (∫ z in ball 0 (2 * R), |outerTensor (U s) (U s) z i j| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)
          ≤ (A ^ 3) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow hnn h1 (by norm_num)
      _ = A ^ ((3 : ℝ) * ((2 : ℝ) / 3)) := by
          rw [← Real.rpow_natCast A 3, ← Real.rpow_mul hA]
          push_cast
          rfl
      _ = A ^ 2 := by
          norm_num
  have hsum_le :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (∫ z in ball 0 (2 * R), |outerTensor (U s) (U s) z i j| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)) ≤
      9 * A ^ 2 := by
    calc
      (∑ i : Fin 3, ∑ j : Fin 3,
          (∫ z in ball 0 (2 * R), |outerTensor (U s) (U s) z i j| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3))
          ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, A ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij_le i j
      _ = 9 * A ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  nlinarith [cz.C_CZ_pos]

/-- Smoothness of `Ph = P - P₀` on `I × B_{2R}`. -/
lemma harmonicPressure_smooth (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hsub : closedBall 0 (2 * R) ⊆ Ω)
    (sol : Solution U P Ω I) :
    smooth (harmonicPressure P (localRieszPressure cz R U)) (ball 0 (2 * R)) I := by
  have hP_ball : smooth P (ball 0 (2 * R)) I :=
    sol.pressure.mono (Set.prod_mono Subset.rfl (ball_subset_closedBall.trans hsub))
  exact smooth_sub hP_ball (localRieszPressure_smooth cz hΩ hI hR hsub sol.velocity)

/-- `Ph = P - P₀` is spatially harmonic on `B_{2R}`,
proved directly from `Solution` and the double Riesz Poisson equation. -/
theorem harmonicPressure_lap_eq_zero (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hsub : closedBall 0 (2 * R) ⊆ Ω)
    (sol : Solution U P Ω I) {s : ℝ} {y : Space} (hs : s ∈ I) (hy : y ∈ ball 0 (2 * R)) :
    lap (harmonicPressure P (localRieszPressure cz R U) s) y = 0 := by
  have hyΩ : y ∈ Ω := hsub (ball_subset_closedBall hy)
  have hP_at : ContDiffAt ℝ 2 (P s) y :=
    (smooth_slice_contDiffAt hΩ hI sol.pressure hs hyΩ).of_le (by simp)
  have hP₀_at : ContDiffAt ℝ 2 (localRieszPressure cz R U s) y :=
    (smooth_slice_contDiffAt isOpen_ball hI
      (localRieszPressure_smooth cz hΩ hI hR hsub sol.velocity) hs hy).of_le (by simp)
  change lap (fun z => P s z - localRieszPressure cz R U s z) y = 0
  rw [lap_sub hP_at hP₀_at, solution_pressure_poisson hΩ hI sol hs hyΩ,
    localRieszPressure_lap cz hΩ hI hR hsub sol.velocity hs hy, sub_self]

/-! ### Differentiation and vector calculus properties of `b` and `V = U + b` -/

lemma smooth_swap_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {B : Set Space} {I : Set ℝ} (hF : smooth F B I) :
    ContDiffOn ℝ ∞ (Function.uncurry fun y s => F s y) (B ×ˢ I) := by
  have hswap : (Function.uncurry fun y s => F s y) =
      (Function.uncurry F) ∘ (ContinuousLinearEquiv.prodComm ℝ Space ℝ) := rfl
  rw [hswap]
  exact hF.comp (ContinuousLinearEquiv.prodComm ℝ Space ℝ).contDiff.contDiffOn
    fun ⟨y, s⟩ ⟨hy, hs⟩ => ⟨hs, hy⟩

@[simp]
lemma pressureDrift_at_neg_one (Ph : Pressure) (y : Space) :
    pressureDrift Ph (-1) y = 0 := by
  simp [pressureDrift]

/-- Each spatial slice `b(s, ·)` is `C^∞` on `B_{2R}`. -/
lemma pressureDrift_contDiffOn {Ph : Pressure} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (hPh : smooth Ph (ball 0 (2 * R)) I) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    ContDiffOn ℝ ∞ (pressureDrift Ph s) (ball 0 (2 * R)) := by
  have hgrad : smooth (fun σ y => grad (Ph σ) y) (ball 0 (2 * R)) I :=
    smooth_grad isOpen_ball hI hPh
  have huIcc : uIcc (-1 : ℝ) s ⊆ I := by
    rw [uIcc_of_le hs.1]
    exact (Icc_subset_Icc_right hs.2).trans hIsub
  have hswap := (smooth_swap_contDiffOn hgrad).mono
    (Set.prod_mono Subset.rfl huIcc)
  exact hswap.parametric_intervalIntegral isOpen_ball

/-- Time derivative of `b`: `∂_s b(s, y) = ∇ Ph(s, y)` for `s ∈ [-1, 0]`, `y ∈ B_{2R}`. -/
theorem pressureDrift_deriv_time {Ph : Pressure} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (hPh : smooth Ph (ball 0 (2 * R)) I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    deriv (fun σ => pressureDrift Ph σ y) s = grad (Ph s) y := by
  have hgrad : smooth (fun σ z => grad (Ph σ) z) (ball 0 (2 * R)) I :=
    smooth_grad isOpen_ball hI hPh
  have hcont_I : ContinuousOn (fun σ => grad (Ph σ) y) I := by
    intro σ hσ
    exact (smooth_time_continuousAt isOpen_ball hI hgrad hσ hy).continuousWithinAt
  have huIcc : uIcc (-1 : ℝ) s ⊆ I := by
    rw [uIcc_of_le hs.1]
    exact (Icc_subset_Icc_right hs.2).trans hIsub
  have hsI : s ∈ I := hIsub hs
  have hint : IntervalIntegrable (fun σ => grad (Ph σ) y) volume (-1) s :=
    (hcont_I.mono huIcc).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun σ => grad (Ph σ) y) (𝓝 s) volume :=
    ⟨I, hI.mem_nhds hsI, hcont_I.aestronglyMeasurable hI.measurableSet⟩
  have hcontAt : ContinuousAt (fun σ => grad (Ph σ) y) s :=
    hcont_I.continuousAt (hI.mem_nhds hsI)
  exact intervalIntegral.deriv_integral_right hint hmeas hcontAt

/-- Parametric differentiation under the time integral for smooth space-time fields. -/
lemma dx_intervalIntegral_of_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → Space → E} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (hF : smooth F (ball 0 (2 * R)) I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) (i : Fin 3) :
    dx (fun z => ∫ σ in (-1 : ℝ)..s, F σ z) i y =
      ∫ σ in (-1 : ℝ)..s, dx (F σ) i y := by
  have huIcc : uIcc (-1 : ℝ) s ⊆ I := by
    rw [uIcc_of_le hs.1]
    exact (Icc_subset_Icc_right hs.2).trans hIsub
  have hswap : ContDiffOn ℝ 1 (Function.uncurry fun z σ => F σ z)
      (ball 0 (2 * R) ×ˢ uIcc (-1 : ℝ) s) :=
    ((smooth_swap_contDiffOn hF).mono (Set.prod_mono Subset.rfl huIcc)).of_le (by simp)
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_ball.mem_nhds hy) hswap
  rw [dx, hfderiv.fderiv]
  let L : (Space →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (direction i)
  have hcont_fderiv : ContinuousOn (fun σ => fderiv ℝ (F σ) y) (uIcc (-1 : ℝ) s) := by
    intro σ hσ
    have hFat := smooth_contDiffAt isOpen_ball hI hF (huIcc hσ) hy
    have h1 : ContDiffAt ℝ ∞ (fun τ => fderiv ℝ (Function.uncurry F) (τ, y)) σ :=
      (hFat.fderiv_right (m := ∞) (by simp)).comp σ
        ((contDiffAt_id (x := σ)).prodMk contDiffAt_const)
    let R_inr : (ℝ × Space →L[ℝ] E) →L[ℝ] (Space →L[ℝ] E) :=
      ContinuousLinearMap.compL ℝ Space (ℝ × Space) E |>.flip (ContinuousLinearMap.inr ℝ ℝ Space)
    have hev : (fun τ => fderiv ℝ (F τ) y) =ᶠ[𝓝 σ]
        fun τ => R_inr (fderiv ℝ (Function.uncurry F) (τ, y)) := by
      filter_upwards [hI.mem_nhds (huIcc hσ)] with τ hτ
      ext v
      have hdiff : DifferentiableAt ℝ (Function.uncurry F) (τ, y) :=
        (smooth_contDiffAt isOpen_ball hI hF hτ hy).differentiableAt (by simp)
      have hc : HasFDerivAt (F τ)
          ((fderiv ℝ (Function.uncurry F) (τ, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) y :=
        hdiff.hasFDerivAt.comp y ((hasFDerivAt_const τ y).prodMk (hasFDerivAt_id y))
      rw [hc.fderiv]
      rfl
    exact ((R_inr.continuous.continuousAt.comp h1.continuousAt).congr hev.symm).continuousWithinAt
  change L (∫ σ in (-1 : ℝ)..s, fderiv ℝ (F σ) y) = ∫ σ in (-1 : ℝ)..s, L (fderiv ℝ (F σ) y)
  exact (L.intervalIntegral_comp_comm hcont_fderiv.intervalIntegrable).symm

lemma pressureDrift_dx {Ph : Pressure} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (hPh : smooth Ph (ball 0 (2 * R)) I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) (i : Fin 3) :
    dx (pressureDrift Ph s) i y = ∫ σ in (-1 : ℝ)..s, dx (grad (Ph σ)) i y :=
  dx_intervalIntegral_of_smooth hI hIsub (smooth_grad isOpen_ball hI hPh) hs hy i

lemma pressureDrift_dx_dx {Ph : Pressure} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (hPh : smooth Ph (ball 0 (2 * R)) I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) (i j : Fin 3) :
    dx (dx (pressureDrift Ph s) i) j y =
      ∫ σ in (-1 : ℝ)..s, dx (dx (grad (Ph σ)) i) j y := by
  have hev : dx (pressureDrift Ph s) i =ᶠ[𝓝 y]
      fun z => ∫ σ in (-1 : ℝ)..s, dx (grad (Ph σ)) i z := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact pressureDrift_dx hI hIsub hPh hs hz i
  rw [dx_congr_nhds hev j]
  exact dx_intervalIntegral_of_smooth hI hIsub
    (smooth_dx isOpen_ball hI (smooth_grad isOpen_ball hI hPh) i) hs hy j

/-- `b(s, ·)` is curl-free on `B_{2R}`. -/
theorem pressureDrift_curl_eq_zero {Ph : Pressure} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (hPh : smooth Ph (ball 0 (2 * R)) I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    curl (pressureDrift Ph s) y = 0 := by
  have huIcc : uIcc (-1 : ℝ) s ⊆ I := by
    rw [uIcc_of_le hs.1]
    exact (Icc_subset_Icc_right hs.2).trans hIsub
  have hdx_symm : ∀ i j : Fin 3,
      dx (pressureDrift Ph s) i y j = dx (pressureDrift Ph s) j y i := by
    intro i j
    rw [pressureDrift_dx hI hIsub hPh hs hy i, pressureDrift_dx hI hIsub hPh hs hy j]
    let Pj : Space →L[ℝ] ℝ := EuclideanSpace.proj j
    let Pi : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have hcont : ∀ k : Fin 3,
        ContinuousOn (fun σ => dx (grad (Ph σ)) k y) (uIcc (-1 : ℝ) s) := by
      intro k σ hσ
      exact (smooth_time_continuousAt isOpen_ball hI
        (smooth_dx isOpen_ball hI (smooth_grad isOpen_ball hI hPh) k)
        (huIcc hσ) hy).continuousWithinAt
    change Pj (∫ σ in (-1 : ℝ)..s, dx (grad (Ph σ)) i y) =
      Pi (∫ σ in (-1 : ℝ)..s, dx (grad (Ph σ)) j y)
    rw [← Pj.intervalIntegral_comp_comm (hcont i).intervalIntegrable,
      ← Pi.intervalIntegral_comp_comm (hcont j).intervalIntegrable]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    have hq : ContDiffAt ℝ 2 (Ph σ) y :=
      (smooth_slice_contDiffAt isOpen_ball hI hPh (huIcc hσ) hy).of_le (by simp)
    exact dx_symm_of_curl_eq_zero (curl_grad_eq_zero hq) j i
  ext k
  fin_cases k <;> dsimp [curl] <;> simp [hdx_symm]

/-- `b(s, ·)` is solenoidal (`divV (b s) = 0`) on `B_{2R}` whenever `Ph` is spatially harmonic
. -/
theorem pressureDrift_divV_eq_zero {Ph : Pressure} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (hPh : smooth Ph (ball 0 (2 * R)) I)
    (hharm : ∀ σ ∈ I, ∀ z ∈ ball 0 (2 * R), lap (Ph σ) z = 0)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    divV (pressureDrift Ph s) y = 0 := by
  have huIcc : uIcc (-1 : ℝ) s ⊆ I := by
    rw [uIcc_of_le hs.1]
    exact (Icc_subset_Icc_right hs.2).trans hIsub
  have hcont : ∀ i : Fin 3,
      ContinuousOn (fun σ => dx (grad (Ph σ)) i y) (uIcc (-1 : ℝ) s) := by
    intro i σ hσ
    exact (smooth_time_continuousAt isOpen_ball hI
      (smooth_dx isOpen_ball hI (smooth_grad isOpen_ball hI hPh) i)
      (huIcc hσ) hy).continuousWithinAt
  have hcoord : ∀ i : Fin 3,
      dx (pressureDrift Ph s) i y i = ∫ σ in (-1 : ℝ)..s, dx (grad (Ph σ)) i y i := by
    intro i
    rw [pressureDrift_dx hI hIsub hPh hs hy i]
    exact ((EuclideanSpace.proj i).intervalIntegral_comp_comm ((hcont i).intervalIntegrable (μ := volume))).symm
  simp only [divV, hcoord]
  have hsum (i : Fin 3) : IntervalIntegrable (fun σ => dx (grad (Ph σ)) i y i) volume (-1) s :=
    ((EuclideanSpace.proj i).continuous.comp_continuousOn (hcont i)).intervalIntegrable
  rw [intervalIntegral_finset_sum Finset.univ fun i _ => hsum i]
  have hzero : ∀ σ ∈ uIcc (-1 : ℝ) s, (∑ i : Fin 3, dx (grad (Ph σ)) i y i) = 0 := by
    intro σ hσ
    have hq : ContDiffAt ℝ 2 (Ph σ) y :=
      (smooth_slice_contDiffAt isOpen_ball hI hPh (huIcc hσ) hy).of_le (by simp)
    change divV (grad (Ph σ)) y = 0
    rw [divV_grad hq, hharm σ (huIcc hσ) y hy]
  rw [intervalIntegral.integral_congr hzero]
  simp

/-- `b(s, ·)` is spatially harmonic (`lap (b s) = 0`) on `B_{2R}` whenever `Ph` is spatially
harmonic. -/
theorem pressureDrift_lap_eq_zero {Ph : Pressure} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (hPh : smooth Ph (ball 0 (2 * R)) I)
    (hharm : ∀ σ ∈ I, ∀ z ∈ ball 0 (2 * R), lap (Ph σ) z = 0)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    lap (pressureDrift Ph s) y = 0 := by
  have huIcc : uIcc (-1 : ℝ) s ⊆ I := by
    rw [uIcc_of_le hs.1]
    exact (Icc_subset_Icc_right hs.2).trans hIsub
  have hcont : ∀ i : Fin 3,
      ContinuousOn (fun σ => dx (dx (grad (Ph σ)) i) i y) (uIcc (-1 : ℝ) s) := by
    intro i σ hσ
    exact (smooth_time_continuousAt isOpen_ball hI
      (smooth_dx isOpen_ball hI
        (smooth_dx isOpen_ball hI (smooth_grad isOpen_ball hI hPh) i) i)
      (huIcc hσ) hy).continuousWithinAt
  simp only [lap, pressureDrift_dx_dx hI hIsub hPh hs hy]
  rw [intervalIntegral_finset_sum Finset.univ fun i _ => (hcont i).intervalIntegrable]
  have hzero : ∀ σ ∈ uIcc (-1 : ℝ) s,
      (∑ i : Fin 3, dx (dx (grad (Ph σ)) i) i y) = 0 := by
    intro σ hσ
    ext k
    rw [space_sum_apply]
    change (∑ i : Fin 3, dx (dx (grad (Ph σ)) i) i y k) = 0
    have hq_all : ∀ z ∈ ball 0 (2 * R), ContDiffAt ℝ ∞ (Ph σ) z := fun z hz =>
      smooth_slice_contDiffAt isOpen_ball hI hPh (huIcc hσ) hz
    have hcoord_eq : ∀ i : Fin 3,
        dx (dx (grad (Ph σ)) i) i y k = dx (dx (dx (Ph σ) i) i) k y := by
      intro i
      have hev1 : dx (grad (Ph σ)) i =ᶠ[𝓝 y]
          fun z => WithLp.toLp 2 (fun l => dx (dx (Ph σ) l) i z) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        have hd : ∀ l : Fin 3, DifferentiableAt ℝ (dx (Ph σ) l) z :=
          differentiableAt_dx_of_contDiffAt2 ((hq_all z hz).of_le (by simp))
        exact dx_toLp hd i
      have hd2 : ∀ l : Fin 3, DifferentiableAt ℝ (dx (dx (Ph σ) l) i) y := by
        intro l
        have hl : ContDiffAt ℝ ∞ (dx (Ph σ) l) y :=
          (ContinuousLinearMap.apply ℝ ℝ (direction l)).contDiff.contDiffAt.comp y
            ((hq_all y hy).fderiv_right (m := ∞) (by simp))
        exact differentiableAt_dx_of_contDiffAt2 (hl.of_le (by simp)) i
      rw [dx_congr_nhds hev1 i, dx_toLp hd2 i]
      change dx (dx (dx (Ph σ) k) i) i y = dx (dx (dx (Ph σ) i) i) k y
      have hev2 : dx (dx (Ph σ) k) i =ᶠ[𝓝 y] dx (dx (Ph σ) i) k := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact dx_comm ((hq_all z hz).of_le (by simp)) i k
      rw [dx_congr_nhds hev2 i]
      have hi : ContDiffAt ℝ ∞ (dx (Ph σ) i) y :=
        (ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.contDiffAt.comp y
          ((hq_all y hy).fderiv_right (m := ∞) (by simp))
      exact dx_comm (hi.of_le (by simp)) i k
    simp_rw [hcoord_eq]
    have hsum_dx : ∑ i : Fin 3, dx (dx (dx (Ph σ) i) i) k y =
        dx (lap (Ph σ)) k y := by
      unfold lap
      refine (dx_finset_sum Finset.univ (fun i _ => ?_) k).symm
      have hi : ContDiffAt ℝ ∞ (dx (Ph σ) i) y :=
        (ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.contDiffAt.comp y
          ((hq_all y hy).fderiv_right (m := ∞) (by simp))
      exact differentiableAt_dx_of_contDiffAt2 (hi.of_le (by simp)) i
    rw [hsum_dx]
    have hlap_zero : lap (Ph σ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hharm σ (huIcc hσ) z hz
    rw [dx_congr_nhds hlap_zero k, dx_zero]
  rw [intervalIntegral.integral_congr hzero]
  simp

/-- Corrected velocity `V = U + b` is solenoidal on `B_{2R}`. -/
theorem correctedVelocity_divV_eq_zero
    {U : Velocity} {P P₀ : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hsub : ball 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    (hP₀ : smooth P₀ (ball 0 (2 * R)) I)
    (hharm : ∀ σ ∈ I, ∀ z ∈ ball 0 (2 * R), lap (harmonicPressure P P₀ σ) z = 0)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    divV (correctedVelocity U (pressureDrift (harmonicPressure P P₀)) s) y = 0 := by
  let Ph := harmonicPressure P P₀
  have hPh : smooth Ph (ball 0 (2 * R)) I :=
    smooth_sub (sol.pressure.mono (Set.prod_mono Subset.rfl hsub)) hP₀
  have hU_diff : DifferentiableAt ℝ (U s) y :=
    (smooth_slice_contDiffAt hΩ hI sol.velocity (hIsub hs) (hsub hy)).differentiableAt (by simp)
  have hb_diff : DifferentiableAt ℝ (pressureDrift Ph s) y :=
    ((pressureDrift_contDiffOn hI hIsub hPh hs).contDiffAt
      (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  change divV (fun z => U s z + pressureDrift Ph s z) y = 0
  rw [divV_add hU_diff hb_diff, sol.solenoidal s (hIsub hs) y (hsub hy),
    pressureDrift_divV_eq_zero hI hIsub hPh hharm hs hy, add_zero]

/-- Corrected velocity `V = U + b` has the exact same vorticity (`curl`) as `U` on `B_{2R}`. -/
theorem correctedVelocity_curl_eq
    {U : Velocity} {P P₀ : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hsub : ball 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    (hP₀ : smooth P₀ (ball 0 (2 * R)) I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    curl (correctedVelocity U (pressureDrift (harmonicPressure P P₀)) s) y =
      curl (U s) y := by
  let Ph := harmonicPressure P P₀
  have hPh : smooth Ph (ball 0 (2 * R)) I :=
    smooth_sub (sol.pressure.mono (Set.prod_mono Subset.rfl hsub)) hP₀
  have hU_diff : DifferentiableAt ℝ (U s) y :=
    (smooth_slice_contDiffAt hΩ hI sol.velocity (hIsub hs) (hsub hy)).differentiableAt (by simp)
  have hb_diff : DifferentiableAt ℝ (pressureDrift Ph s) y :=
    ((pressureDrift_contDiffOn hI hIsub hPh hs).contDiffAt
      (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  change curl (fun z => U s z + pressureDrift Ph s z) y = curl (U s) y
  rw [curl_add hU_diff hb_diff, pressureDrift_curl_eq_zero hI hIsub hPh hs hy, add_zero]

/-- Evolution integral representation of `b(s, y)`:
`b(s) = U(-1) - U(s) + ∫_{-1}^s (Δ U - div(U ⊗ U) - ∇ P₀) dσ`. -/
theorem pressureDrift_eq_evolution_integral
    {U : Velocity} {P P₀ : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hsub : ball 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    (hP₀ : smooth P₀ (ball 0 (2 * R)) I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    pressureDrift (harmonicPressure P P₀) s y =
      U (-1) y - U s y +
        ∫ σ in (-1 : ℝ)..s,
          (lap (U σ) y - divOuter (U σ) (U σ) y - grad (P₀ σ) y) := by
  let Ph := harmonicPressure P P₀
  have huIcc : uIcc (-1 : ℝ) s ⊆ I := by
    rw [uIcc_of_le hs.1]
    exact (Icc_subset_Icc_right hs.2).trans hIsub
  have hyΩ : y ∈ Ω := hsub hy
  have hgrad_eq : ∀ σ ∈ uIcc (-1 : ℝ) s,
      grad (Ph σ) y =
        -deriv (fun τ => U τ y) σ +
          (lap (U σ) y - divOuter (U σ) (U σ) y - grad (P₀ σ) y) := by
    intro σ hσ
    have hσI : σ ∈ I := huIcc hσ
    have hσ_int : σ ∈ interior I := by rwa [hI.interior_eq]
    have hP_diff : DifferentiableAt ℝ (P σ) y :=
      (smooth_slice_contDiffAt hΩ hI sol.pressure hσI hyΩ).differentiableAt (by simp)
    have hP₀_diff : DifferentiableAt ℝ (P₀ σ) y :=
      (smooth_slice_contDiffAt isOpen_ball hI hP₀ hσI hy).differentiableAt (by simp)
    have hU_diff : DifferentiableAt ℝ (U σ) y :=
      (smooth_slice_contDiffAt hΩ hI sol.velocity hσI hyΩ).differentiableAt (by simp)
    have hmom := sol.momentum σ hσ_int y hyΩ
    have hph : grad (Ph σ) y = grad (P σ) y - grad (P₀ σ) y :=
      grad_sub hP_diff hP₀_diff
    rw [hph, divOuter_eq_fderiv hU_diff hU_diff (sol.solenoidal σ hσI y hyΩ)]
    ext i
    have hmi := congrArg (fun v : Space => v i) hmom
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at hmi ⊢
    linarith
  have hdt_cont : ContinuousOn (fun σ => deriv (fun τ => U τ y) σ) (uIcc (-1 : ℝ) s) := by
    intro σ hσ
    let L : (ℝ × Space →L[ℝ] Space) →L[ℝ] Space :=
      ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))
    have hUat := smooth_contDiffAt hΩ hI sol.velocity (huIcc hσ) hyΩ
    have h1 : ContDiffAt ℝ ∞ (fun τ => L (fderiv ℝ (Function.uncurry U) (τ, y))) σ :=
      L.contDiff.contDiffAt.comp σ
        ((hUat.fderiv_right (m := ∞) (by simp)).comp σ
          ((contDiffAt_id (x := σ)).prodMk contDiffAt_const))
    have hev : (fun τ => deriv (fun r => U r y) τ) =ᶠ[𝓝 σ]
        fun τ => L (fderiv ℝ (Function.uncurry U) (τ, y)) := by
      filter_upwards [hI.mem_nhds (huIcc hσ)] with τ hτ
      exact uncurry_deriv_eq ((smooth_contDiffAt hΩ hI sol.velocity hτ hyΩ).differentiableAt (by simp))
    exact (h1.continuousAt.congr hev.symm).continuousWithinAt
  have hrhs_cont : ContinuousOn
      (fun σ => lap (U σ) y - divOuter (U σ) (U σ) y - grad (P₀ σ) y) (uIcc (-1 : ℝ) s) := by
    have hlap_s : smooth (fun σ z => lap (U σ) z) Ω I := by
      unfold lap
      intro p hp
      exact ContDiffWithinAt.sum fun i _ =>
        smooth_dx hΩ hI (smooth_dx hΩ hI sol.velocity i) i p hp
    have hdo_s : smooth (fun σ z => divOuter (U σ) (U σ) z) Ω I := by
      refine (contDiffOn_piLp 2).2 fun i => ?_
      change ContDiffOn ℝ ∞
        (fun x : ℝ × Space => ∑ j : Fin 3,
          Function.uncurry (fun σ z => dx (fun w => U σ w j * U σ w i) j z) x) (I ×ˢ Ω)
      intro p hp
      exact ContDiffWithinAt.sum fun j _ =>
        smooth_dx hΩ hI (smooth_mul (smooth_coord sol.velocity j) (smooth_coord sol.velocity i))
          j p hp
    have hgrad₀_s : smooth (fun σ z => grad (P₀ σ) z) (ball 0 (2 * R)) I :=
      smooth_grad isOpen_ball hI hP₀
    intro σ hσ
    have hc1 : ContinuousAt (fun τ => lap (U τ) y) σ :=
      smooth_time_continuousAt hΩ hI hlap_s (huIcc hσ) hyΩ
    have hc2 : ContinuousAt (fun τ => divOuter (U τ) (U τ) y) σ :=
      smooth_time_continuousAt hΩ hI hdo_s (huIcc hσ) hyΩ
    have hc3 : ContinuousAt (fun τ => grad (P₀ τ) y) σ :=
      smooth_time_continuousAt isOpen_ball hI hgrad₀_s (huIcc hσ) hy
    exact ((hc1.sub hc2).sub hc3).continuousWithinAt
  have hdt_neg_int : IntervalIntegrable (fun σ => -deriv (fun τ => U τ y) σ) volume (-1) s :=
    hdt_cont.neg.intervalIntegrable
  dsimp [pressureDrift]
  rw [intervalIntegral.integral_congr hgrad_eq,
    intervalIntegral.integral_add hdt_neg_int hrhs_cont.intervalIntegrable,
    intervalIntegral.integral_neg]
  have hftc : ∫ σ in (-1 : ℝ)..s, deriv (fun τ => U τ y) σ = U s y - U (-1) y := by
    refine intervalIntegral.integral_deriv_eq_sub (fun σ hσ => ?_) hdt_cont.intervalIntegrable
    exact ((smooth_contDiffAt hΩ hI sol.velocity (huIcc hσ) hyΩ).comp σ
      ((contDiffAt_id (x := σ)).prodMk contDiffAt_const)).differentiableAt (by simp)
  rw [hftc, neg_sub]

/-- Equation (6.2) for the corrected velocity `V = U + b`:
`∂_s V - Δ V = - (U · ∇) U - ∇ P₀`. -/
theorem correctedVelocity_heat_eq
    {U : Velocity} {P P₀ : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hsub : ball 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    (hP₀ : smooth P₀ (ball 0 (2 * R)) I)
    (hharm : ∀ σ ∈ I, ∀ z ∈ ball 0 (2 * R), lap (harmonicPressure P P₀ σ) z = 0)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    deriv (fun σ => correctedVelocity U (pressureDrift (harmonicPressure P P₀)) σ y) s -
        lap (correctedVelocity U (pressureDrift (harmonicPressure P P₀)) s) y =
      -fderiv ℝ (U s) y (U s y) - grad (P₀ s) y := by
  let Ph := harmonicPressure P P₀
  let b := pressureDrift Ph
  have hsI : s ∈ I := hIsub hs
  have hs_int : s ∈ interior I := by rwa [hI.interior_eq]
  have hyΩ : y ∈ Ω := hsub hy
  have hPh : smooth Ph (ball 0 (2 * R)) I :=
    smooth_sub (sol.pressure.mono (Set.prod_mono Subset.rfl hsub)) hP₀
  have hU_time : DifferentiableAt ℝ (fun σ => U σ y) s :=
    ((smooth_contDiffAt hΩ hI sol.velocity hsI hyΩ).comp s
      ((contDiffAt_id (x := s)).prodMk contDiffAt_const)).differentiableAt (by simp)
  have hb_hasDeriv : HasDerivAt (fun σ => b σ y) (grad (Ph s) y) s := by
    have hgrad : smooth (fun σ z => grad (Ph σ) z) (ball 0 (2 * R)) I :=
      smooth_grad isOpen_ball hI hPh
    have hcont_I : ContinuousOn (fun σ => grad (Ph σ) y) I := fun σ hσ =>
      (smooth_time_continuousAt isOpen_ball hI hgrad hσ hy).continuousWithinAt
    have huIcc : uIcc (-1 : ℝ) s ⊆ I := by
      rw [uIcc_of_le hs.1]
      exact (Icc_subset_Icc_right hs.2).trans hIsub
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont_I.mono huIcc).intervalIntegrable
      ⟨I, hI.mem_nhds hsI, hcont_I.aestronglyMeasurable hI.measurableSet⟩
      (hcont_I.continuousAt (hI.mem_nhds hsI))
  have hderiv_V :
      deriv (fun σ => correctedVelocity U b σ y) s =
        deriv (fun σ => U σ y) s + grad (Ph s) y :=
    (hU_time.hasDerivAt.add hb_hasDeriv).deriv
  have hU_c2 : ContDiffAt ℝ 2 (U s) y :=
    (smooth_slice_contDiffAt hΩ hI sol.velocity hsI hyΩ).of_le (by simp)
  have hb_c2 : ContDiffAt ℝ 2 (b s) y :=
    ((pressureDrift_contDiffOn hI hIsub hPh hs).contDiffAt (isOpen_ball.mem_nhds hy)).of_le
      (by simp)
  have hlap_V : lap (correctedVelocity U b s) y = lap (U s) y := by
    change lap (fun z => U s z + b s z) y = lap (U s) y
    rw [lap_add hU_c2 hb_c2, pressureDrift_lap_eq_zero hI hIsub hPh hharm hs hy, add_zero]
  have hP_diff : DifferentiableAt ℝ (P s) y :=
    (smooth_slice_contDiffAt hΩ hI sol.pressure hsI hyΩ).differentiableAt (by simp)
  have hP₀_diff : DifferentiableAt ℝ (P₀ s) y :=
    (smooth_slice_contDiffAt isOpen_ball hI hP₀ hsI hy).differentiableAt (by simp)
  have hgrad_ph : grad (Ph s) y = grad (P s) y - grad (P₀ s) y :=
    grad_sub hP_diff hP₀_diff
  have hmom := sol.momentum s hs_int y hyΩ
  rw [hderiv_V, hlap_V, hgrad_ph]
  ext i
  have hmi := congrArg (fun v : Space => v i) hmom
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at hmi ⊢
  linarith

/-- Equation (6.2) in tensor-divergence form:
`∂_s V - Δ V = - div(U ⊗ U) - ∇ P₀`. -/
theorem correctedVelocity_heat_eq_divOuter
    {U : Velocity} {P P₀ : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hsub : ball 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    (hP₀ : smooth P₀ (ball 0 (2 * R)) I)
    (hharm : ∀ σ ∈ I, ∀ z ∈ ball 0 (2 * R), lap (harmonicPressure P P₀ σ) z = 0)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    deriv (fun σ => correctedVelocity U (pressureDrift (harmonicPressure P P₀)) σ y) s -
        lap (correctedVelocity U (pressureDrift (harmonicPressure P P₀)) s) y =
      -divOuter (U s) (U s) y - grad (P₀ s) y := by
  have hU_diff : DifferentiableAt ℝ (U s) y :=
    (smooth_slice_contDiffAt hΩ hI sol.velocity (hIsub hs) (hsub hy)).differentiableAt (by simp)
  rw [correctedVelocity_heat_eq hΩ hI hsub hIsub sol hP₀ hharm hs hy,
    divOuter_eq_fderiv hU_diff hU_diff (sol.solenoidal s (hIsub hs) y (hsub hy))]

/-- The Jia–Šverák perturbed Navier–Stokes drift equation for `V = U + b` with drift `a = -b`
and modified pressure `p' = P₀ + |b|² / 2`:
`deriv V - lap V + D V (V + a) + D a V + grad p' = 0` for `a = -b`. -/
theorem correctedVelocity_drift_eq
    {U : Velocity} {P P₀ : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hsub : ball 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    (hP₀ : smooth P₀ (ball 0 (2 * R)) I)
    (hharm : ∀ σ ∈ I, ∀ z ∈ ball 0 (2 * R), lap (harmonicPressure P P₀ σ) z = 0)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    let b := pressureDrift (harmonicPressure P P₀)
    let V := correctedVelocity U b
    let a : Velocity := fun σ z => -b σ z
    let p' := modifiedPressure P₀ b
    deriv (fun σ => V σ y) s - lap (V s) y +
      fderiv ℝ (V s) y (V s y + a s y) +
      fderiv ℝ (a s) y (V s y) +
      grad (p' s) y = 0 := by
  intro b V a p'
  have hPh : smooth (harmonicPressure P P₀) (ball 0 (2 * R)) I :=
    smooth_sub (sol.pressure.mono (Set.prod_mono Subset.rfl hsub)) hP₀
  have hU_diff : DifferentiableAt ℝ (U s) y :=
    (smooth_slice_contDiffAt hΩ hI sol.velocity (hIsub hs) (hsub hy)).differentiableAt (by simp)
  have hb_diff : DifferentiableAt ℝ (b s) y :=
    ((pressureDrift_contDiffOn hI hIsub hPh hs).contDiffAt
      (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hP₀_diff : DifferentiableAt ℝ (P₀ s) y :=
    (smooth_slice_contDiffAt isOpen_ball hI hP₀ (hIsub hs) hy).differentiableAt (by simp)
  have hbnorm_diff : DifferentiableAt ℝ (fun z => ‖b s z‖ ^ 2 / 2) y := by
    have hbc : ∀ j : Fin 3, DifferentiableAt ℝ (fun z => b s z j) y :=
      space_coord_differentiableAt hb_diff
    have hsq : ∀ j : Fin 3, DifferentiableAt ℝ (fun z => b s z j * b s z j) y := fun j => by
      change DifferentiableAt ℝ ((fun z => b s z j) * (fun z => b s z j)) y
      exact (hbc j).mul (hbc j)
    have heq : (fun z => ‖b s z‖ ^ 2 / 2) =
        fun z => (1 / 2 : ℝ) * ∑ j : Fin 3, b s z j * b s z j := by
      ext z
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [sq]
      ring
    rw [heq]
    exact (DifferentiableAt.fun_sum fun j _ => hsq j).const_mul _
  have hVa : V s y + a s y = U s y := by
    dsimp [V, a, correctedVelocity]
    exact add_neg_cancel_right (U s y) (b s y)
  have hfderiv_V : fderiv ℝ (V s) y (U s y) =
      fderiv ℝ (U s) y (U s y) + fderiv ℝ (b s) y (U s y) := by
    have h : HasFDerivAt (fun z => U s z + b s z) (fderiv ℝ (U s) y + fderiv ℝ (b s) y) y :=
      hU_diff.hasFDerivAt.add hb_diff.hasFDerivAt
    change (fderiv ℝ (fun z => U s z + b s z) y) (U s y) = _
    rw [h.fderiv]
    rfl
  have hfderiv_a : fderiv ℝ (a s) y (V s y) =
      -fderiv ℝ (b s) y (U s y) - fderiv ℝ (b s) y (b s y) := by
    have h : HasFDerivAt (a s) (-fderiv ℝ (b s) y) y := hb_diff.hasFDerivAt.neg
    rw [h.fderiv]
    dsimp [V, correctedVelocity]
    simp [map_add, sub_eq_add_neg]
  have hcurl_b : curl (b s) y = 0 :=
    pressureDrift_curl_eq_zero hI hIsub hPh hs hy
  have hbb : fderiv ℝ (b s) y (b s y) = grad (fun z => ‖b s z‖ ^ 2 / 2) y :=
    curl_eq_zero_fderiv_self hb_diff hcurl_b
  have hgrad_p' : grad (p' s) y = grad (P₀ s) y + grad (fun z => ‖b s z‖ ^ 2 / 2) y :=
    grad_add hP₀_diff hbnorm_diff
  have hheat := correctedVelocity_heat_eq hΩ hI hsub hIsub sol hP₀ hharm hs hy
  change deriv (fun σ => V σ y) s - lap (V s) y = -fderiv ℝ (U s) y (U s y) - grad (P₀ s) y at hheat
  rw [hheat, hVa, hfderiv_V, hfderiv_a, hbb, hgrad_p']
  abel

/-! ### Direct specialization to `P₀ = localRieszPressure cz R U` without assuming harmonicity -/

theorem correctedVelocity_divV_eq_zero_cz (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hsub : closedBall 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    divV (correctedVelocity U
      (pressureDrift (harmonicPressure P (localRieszPressure cz R U))) s) y = 0 :=
  correctedVelocity_divV_eq_zero hΩ hI (ball_subset_closedBall.trans hsub) hIsub sol
    (localRieszPressure_smooth cz hΩ hI hR hsub sol.velocity)
    (fun _ hσ _ hz => harmonicPressure_lap_eq_zero cz hΩ hI hR hsub sol hσ hz) hs hy

theorem correctedVelocity_curl_eq_cz (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hsub : closedBall 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    curl (correctedVelocity U
      (pressureDrift (harmonicPressure P (localRieszPressure cz R U))) s) y = curl (U s) y :=
  correctedVelocity_curl_eq hΩ hI (ball_subset_closedBall.trans hsub) hIsub sol
    (localRieszPressure_smooth cz hΩ hI hR hsub sol.velocity) hs hy

theorem correctedVelocity_heat_eq_cz (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hsub : closedBall 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    let P₀ := localRieszPressure cz R U
    let V := correctedVelocity U (pressureDrift (harmonicPressure P P₀))
    deriv (fun σ => V σ y) s - lap (V s) y =
      -divOuter (U s) (U s) y - grad (P₀ s) y :=
  correctedVelocity_heat_eq_divOuter hΩ hI (ball_subset_closedBall.trans hsub) hIsub sol
    (localRieszPressure_smooth cz hΩ hI hR hsub sol.velocity)
    (fun _ hσ _ hz => harmonicPressure_lap_eq_zero cz hΩ hI hR hsub sol hσ hz) hs hy

theorem correctedVelocity_drift_eq_cz (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hsub : closedBall 0 (2 * R) ⊆ Ω)
    (hIsub : Icc (-1 : ℝ) 0 ⊆ I) (sol : Solution U P Ω I)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 (2 * R)) :
    let P₀ := localRieszPressure cz R U
    let b := pressureDrift (harmonicPressure P P₀)
    let V := correctedVelocity U b
    let a : Velocity := fun σ z => -b σ z
    let p' := modifiedPressure P₀ b
    deriv (fun σ => V σ y) s - lap (V s) y +
      fderiv ℝ (V s) y (V s y + a s y) +
      fderiv ℝ (a s) y (V s y) +
      grad (p' s) y = 0 :=
  correctedVelocity_drift_eq hΩ hI (ball_subset_closedBall.trans hsub) hIsub sol
    (localRieszPressure_smooth cz hΩ hI hR hsub sol.velocity)
    (fun _ hσ _ hz => harmonicPressure_lap_eq_zero cz hΩ hI hR hsub sol hσ hz) hs hy

end CriticalFlow.PressureAnalysis
