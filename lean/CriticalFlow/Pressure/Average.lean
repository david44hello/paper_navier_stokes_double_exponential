-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Pressure.Kernel

@[expose] public section
noncomputable section

namespace CriticalFlow.PressureAnalysis

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Interval Pointwise

/-! ### Hölder pairing bounds and general compactly-supported test integral estimate -/

lemma closedBall_half_subset_two_mul {y : Space} {R : ℝ} (hR : 0 < R) (hy : y ∈ ball 0 R) :
    closedBall y (R / 2) ⊆ ball (0 : Space) (2 * R) := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hy ⊢
  rw [mem_closedBall, dist_eq_norm] at hz
  have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - y) y
  linarith

lemma holder_pairing_bound {B : Set Space} (hB : MeasurableSet B)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {ψ g : Space → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ z, z ∉ B → ψ z = 0)
    (hψ_cs : HasCompactSupport ψ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict B))
    (hg_int : IntegrableOn (fun z => |g z| ^ q) B volume) :
    |∫ z : Space, ψ z * g z| ≤
      (∫ z : Space, |ψ z| ^ p) ^ (1 / p) * (∫ z in B, |g z| ^ q) ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have heq_set : (∫ z : Space, ψ z * g z) = ∫ z in B, ψ z * g z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [hψ_supp z hz]).symm
  rw [heq_set]
  have hψ_memLp_all : MemLp ψ (ENNReal.ofReal p) volume :=
    hψ_cont.memLp_of_hasCompactSupport hψ_cs
  have hψ_memLp : MemLp ψ (ENNReal.ofReal p) (volume.restrict B) :=
    hψ_memLp_all.restrict B
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hq0 : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have hptop : ENNReal.ofReal p ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hqtop : ENNReal.ofReal q ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hg_memLp : MemLp g (ENNReal.ofReal q) (volume.restrict B) := by
    rw [← integrable_norm_rpow_iff hg_meas hq0 hqtop, ENNReal.toReal_ofReal hq_pos.le]
    simpa [Real.norm_eq_abs,IntegrableOn] using hg_int
  have hψg_norm : |∫ z in B, ψ z * g z| ≤ ∫ z in B, ‖ψ z‖ * ‖g z‖ := by
    calc
      |∫ z in B, ψ z * g z| = ‖∫ z in B, ψ z * g z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z in B, ‖ψ z * g z‖ := norm_integral_le_integral_norm _
      _ = ∫ z in B, ‖ψ z‖ * ‖g z‖ := by
        refine integral_congr_ae (Eventually.of_forall fun z => norm_mul (ψ z) (g z))
  have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hψ_memLp hg_memLp
  have hψ_int_all : Integrable (fun z => |ψ z| ^ p) volume := by
    have h := hψ_memLp_all.integrable_norm_rpow hp0 hptop
    rw [ENNReal.toReal_ofReal hp_pos.le] at h
    simpa [Real.norm_eq_abs] using h
  have hψ_mono : (∫ z in B, ‖ψ z‖ ^ p) ≤ ∫ z : Space, |ψ z| ^ p := by
    have h1 : (∫ z in B, ‖ψ z‖ ^ p) = ∫ z in B, |ψ z| ^ p := by
      simp [Real.norm_eq_abs]
    rw [h1]
    exact setIntegral_le_integral hψ_int_all
      (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _)
  have hψ_rpow_le :
      (∫ z in B, ‖ψ z‖ ^ p) ^ (1 / p) ≤ (∫ z : Space, |ψ z| ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow
      (setIntegral_nonneg hB fun z _ => Real.rpow_nonneg (norm_nonneg _) _)
      hψ_mono (one_div_nonneg.2 hp_pos.le)
  have hg_eq : (∫ z in B, ‖g z‖ ^ q) = ∫ z in B, |g z| ^ q := by
    simp [Real.norm_eq_abs]
  calc
    |∫ z in B, ψ z * g z| ≤ ∫ z in B, ‖ψ z‖ * ‖g z‖ := hψg_norm
    _ ≤ (∫ z in B, ‖ψ z‖ ^ p) ^ (1 / p) * (∫ z in B, ‖g z‖ ^ q) ^ (1 / q) := hhold
    _ ≤ (∫ z : Space, |ψ z| ^ p) ^ (1 / p) * (∫ z in B, |g z| ^ q) ^ (1 / q) := by
      rw [hg_eq]
      exact mul_le_mul_of_nonneg_right hψ_rpow_le
        (Real.rpow_nonneg (setIntegral_nonneg hB fun z _ => Real.rpow_nonneg (abs_nonneg _) _) _)

/-- Fundamental test-function pairing estimate for `b(s, ·)_i` against any smooth `ψ` supported
in `closedBall y ((4/5) * (R/2)) ⊂ ball y (R/2) ⊂ B_{2R}`. -/
lemma pressureDrift_test_integral_bound (cz : CalderonZygmundDoubleRiesz)
    {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R A : ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hR : 0 < R) (hA : 0 ≤ A)
    (hsub : closedBall 0 (2 * R) ⊆ Ω) (hIsub : Icc (-1 : ℝ) 0 ⊆ I)
    (sol : Solution U P Ω I)
    (hcrit : critical U (ball 0 (2 * R)) (Icc (-1 : ℝ) 0) A)
    {s : ℝ} {y : Space} (hs : s ∈ Icc (-1 : ℝ) 0) (hy : y ∈ ball 0 R)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : ∀ z, z ∉ closedBall y ((4 / 5) * (R / 2)) → ψ z = 0)
    (i : Fin 3) :
    let P₀ := localRieszPressure cz R U
    let b := pressureDrift (harmonicPressure P P₀)
    |∫ z : Space, ψ z * b s z i| ≤
      2 * (∫ z : Space, |ψ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A +
      (∫ z : Space, |lap ψ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A +
      (∑ j : Fin 3, (∫ z : Space, |dx ψ j z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * A ^ 2 +
      (∫ z : Space, |dx ψ i z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * (9 * cz.C_CZ * A ^ 2) := by
  intro P₀ b
  have hρ : 0 < R / 2 := by linarith
  have hB2R_sub : ball (0 : Space) (2 * R) ⊆ Ω := ball_subset_closedBall.trans hsub
  have hcb_sub : closedBall y (R / 2) ⊆ ball (0 : Space) (2 * R) :=
    closedBall_half_subset_two_mul hR hy
  have hψ_ball : ∀ z, z ∉ ball y (R / 2) → ψ z = 0 := by
    intro z hz
    refine hψ_supp z fun h => hz ?_
    rw [mem_closedBall] at h; rw [mem_ball]; linarith
  have hψ_B2R : ∀ z, z ∉ ball (0 : Space) (2 * R) → ψ z = 0 :=
    fun z hz => hψ_ball z fun h => hz (hcb_sub (ball_subset_closedBall h))
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall y ((4 / 5) * (R / 2))) fun z hz => by
        by_contra hnot; exact hz (hψ_supp z hnot)
  have hP₀_smooth : smooth P₀ (ball 0 (2 * R)) I :=
    localRieszPressure_smooth cz hΩ hI hR hsub sol.velocity
  have huIcc : uIcc (-1 : ℝ) s ⊆ Icc (-1 : ℝ) 0 := by
    rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
  -- Rewrite `ψ z * b s z i` using `pressureDrift_eq_evolution_integral` on `B_{2R}`
  let G : ℝ → Space → ℝ := fun σ z =>
    (lap (U σ) z - divOuter (U σ) (U σ) z - grad (P₀ σ) z) i
  have hG_smooth : smooth G (ball 0 (2 * R)) I := by
    have hU_ball : smooth U (ball 0 (2 * R)) I :=
      sol.velocity.mono (Set.prod_mono Subset.rfl hB2R_sub)
    have h1 : smooth (fun σ z => (lap (U σ) z) i) (ball 0 (2 * R)) I := by
      refine smooth_coord ?_ i
      unfold lap
      intro p hp
      exact ContDiffWithinAt.sum fun j _ =>
        smooth_dx isOpen_ball hI (smooth_dx isOpen_ball hI hU_ball j) j p hp
    have h2 : smooth (fun σ z => (divOuter (U σ) (U σ) z) i) (ball 0 (2 * R)) I := by
      change ContDiffOn ℝ ∞
        (fun x : ℝ × Space => ∑ j : Fin 3,
          Function.uncurry (fun σ z => dx (fun w => U σ w j * U σ w i) j z) x)
        (I ×ˢ ball 0 (2 * R))
      intro p hp
      exact ContDiffWithinAt.sum fun j _ =>
        smooth_dx isOpen_ball hI
          (smooth_mul (smooth_coord hU_ball j) (smooth_coord hU_ball i)) j p hp
    have h3 : smooth (fun σ z => (grad (P₀ σ) z) i) (ball 0 (2 * R)) I :=
      smooth_dx isOpen_ball hI hP₀_smooth i
    exact smooth_sub (smooth_sub h1 h2) h3
  have hb_formula : ∀ z : Space,
      ψ z * b s z i =
        ψ z * U (-1) z i - ψ z * U s z i +
          ∫ σ in (-1 : ℝ)..s, ψ z * G σ z := by
    intro z
    by_cases hz : z ∈ ball (0 : Space) (2 * R)
    · have hevol := pressureDrift_eq_evolution_integral hΩ hI hB2R_sub hIsub sol hP₀_smooth hs hz
      have hcoord := congrArg (fun v : Space => v i) hevol
      simp only [PiLp.add_apply, PiLp.sub_apply] at hcoord
      have hG_cont : ContinuousOn (fun σ => G σ z) (uIcc (-1 : ℝ) s) := fun σ hσ =>
        (smooth_time_continuousAt isOpen_ball hI hG_smooth (hIsub (huIcc hσ)) hz).continuousWithinAt
      have hproj_int : ((∫ σ in (-1 : ℝ)..s,
          (lap (U σ) z - divOuter (U σ) (U σ) z - grad (P₀ σ) z)) i) =
          ∫ σ in (-1 : ℝ)..s, G σ z := by
        have hvec_smooth : smooth
            (fun τ w => lap (U τ) w - divOuter (U τ) (U τ) w - grad (P₀ τ) w)
            (ball 0 (2 * R)) I := by
          refine (contDiffOn_piLp 2).2 fun k => ?_
          have hU_ball : smooth U (ball 0 (2 * R)) I :=
            sol.velocity.mono (Set.prod_mono Subset.rfl hB2R_sub)
          have h1k : smooth (fun τ w => (lap (U τ) w) k) (ball 0 (2 * R)) I := by
            refine smooth_coord ?_ k; unfold lap; intro p hp
            exact ContDiffWithinAt.sum fun j _ =>
              smooth_dx isOpen_ball hI (smooth_dx isOpen_ball hI hU_ball j) j p hp
          have h2k : smooth (fun τ w => (divOuter (U τ) (U τ) w) k) (ball 0 (2 * R)) I := by
            change ContDiffOn ℝ ∞ (fun x : ℝ × Space => ∑ j : Fin 3,
              Function.uncurry (fun τ w => dx (fun v => U τ v j * U τ v k) j w) x)
              (I ×ˢ ball 0 (2 * R))
            intro p hp
            exact ContDiffWithinAt.sum fun j _ =>
              smooth_dx isOpen_ball hI
                (smooth_mul (smooth_coord hU_ball j) (smooth_coord hU_ball k)) j p hp
          exact smooth_sub (smooth_sub h1k h2k) (smooth_dx isOpen_ball hI hP₀_smooth k)
        have hvec_cont : ContinuousOn
            (fun σ => lap (U σ) z - divOuter (U σ) (U σ) z - grad (P₀ σ) z)
            (uIcc (-1 : ℝ) s) := fun σ hσ =>
          (smooth_time_continuousAt isOpen_ball hI hvec_smooth (hIsub (huIcc hσ)) hz).continuousWithinAt
        exact ((EuclideanSpace.proj i).intervalIntegral_comp_comm (hvec_cont.intervalIntegrable (μ := volume))).symm
      change ψ z * (pressureDrift (harmonicPressure P P₀) s z i) = _
      rw [hcoord, hproj_int, mul_add, mul_sub, ← intervalIntegral.integral_const_mul]
    · simp [hψ_B2R z hz]
  -- Integrability of each piece over `Space` and Fubini swap on `uIoc (-1) s ×ˢ Space`
  have hψU_int : ∀ τ ∈ Icc (-1 : ℝ) 0, Integrable (fun z => ψ z * U τ z i) volume := by
    intro τ hτ
    have hcont : Continuous (fun z => ψ z * U τ z i) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ ball (0 : Space) (2 * R)
      · exact hψ.continuous.continuousAt.mul
          (smooth_slice_contDiffAt hΩ hI (smooth_coord sol.velocity i)
            (hIsub hτ) (hB2R_sub hz)).continuousAt
      · have hz_cb : z ∉ closedBall y ((4 / 5) * (R / 2)) :=
          fun h => hz (hcb_sub (closedBall_subset_closedBall (by linarith) h))
        have hev : (fun w => ψ w * U τ w i) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with w hw
          simp [hψ_supp w hw]
        exact continuousAt_const.congr hev.symm
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall y ((4 / 5) * (R / 2))) fun z hz => by
          by_contra hnot; exact hz (by simp [hψ_supp z hnot]))
  have hprod_contOn : ContinuousOn (Function.uncurry fun σ z => ψ z * G σ z)
      (Icc (-1 : ℝ) s ×ˢ (univ : Set Space)) := by
    intro ⟨σ, z⟩ ⟨hσ, _⟩
    have hσI : σ ∈ I := hIsub (Icc_subset_Icc_right hs.2 hσ)
    by_cases hz : z ∈ ball (0 : Space) (2 * R)
    · have hcG : ContinuousAt (Function.uncurry G) (σ, z) :=
        (smooth_contDiffAt isOpen_ball hI hG_smooth hσI hz).continuousAt
      have hcψ : ContinuousAt (fun q : ℝ × Space => ψ q.2) (σ, z) :=
        hψ.continuous.continuousAt.comp continuousAt_snd
      exact (hcψ.mul hcG).continuousWithinAt
    · have hz_cb : z ∉ closedBall y ((4 / 5) * (R / 2)) :=
        fun h => hz (hcb_sub (closedBall_subset_closedBall (by linarith) h))
      have hev : (Function.uncurry fun τ w => ψ w * G τ w) =ᶠ[𝓝 (σ, z)] fun _ => (0 : ℝ) := by
        have hopen_c : IsOpen ((univ : Set ℝ) ×ˢ (closedBall y ((4 / 5) * (R / 2)))ᶜ) :=
          isOpen_univ.prod isClosed_closedBall.isOpen_compl
        filter_upwards [hopen_c.mem_nhds ⟨trivial, hz_cb⟩] with ⟨τ, w⟩ ⟨_, hw⟩
        simp [hψ_supp w hw]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hprod_int : Integrable (Function.uncurry fun σ z => ψ z * G σ z)
      ((volume.restrict (uIoc (-1 : ℝ) s)).prod volume) := by
    let K : Set (ℝ × Space) := Icc (-1 : ℝ) s ×ˢ closedBall y ((4 / 5) * (R / 2))
    have hK_comp : IsCompact K :=
      isCompact_Icc.prod (isCompact_closedBall y ((4 / 5) * (R / 2)))
    have hK_sub : K ⊆ Icc (-1 : ℝ) s ×ˢ (univ : Set Space) :=
      Set.prod_mono Subset.rfl (subset_univ _)
    have hμ_fin : IsFiniteMeasure (volume.restrict (uIoc (-1 : ℝ) s)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, uIoc_of_le hs.1, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hintK : IntegrableOn (Function.uncurry fun σ z => ψ z * G σ z) K
        ((volume.restrict (uIoc (-1 : ℝ) s)).prod volume) :=
      (hprod_contOn.mono hK_sub).integrableOn_compact hK_comp
    rw [← integrable_indicator_iff hK_comp.measurableSet] at hintK
    have hmeas_eq : ((volume.restrict (uIoc (-1 : ℝ) s)).prod (volume : Measure Space)) =
        ((volume : Measure ℝ).prod (volume : Measure Space)).restrict
          (uIoc (-1 : ℝ) s ×ˢ (univ : Set Space)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmeas_eq] at hintK ⊢
    refine hintK.congr ?_
    have hae_mem := ae_restrict_mem (μ := (volume : Measure ℝ).prod (volume : Measure Space))
      (measurableSet_uIoc.prod MeasurableSet.univ) (s := uIoc (-1 : ℝ) s ×ˢ (univ : Set Space))
    filter_upwards [hae_mem] with ⟨σ, z⟩ ⟨hσ_uIoc, _⟩
    have hσ : σ ∈ Icc (-1 : ℝ) s := by
      rw [uIoc_of_le hs.1] at hσ_uIoc
      exact Ioc_subset_Icc_self hσ_uIoc
    by_cases hz : z ∈ closedBall y ((4 / 5) * (R / 2))
    · have hmem : (σ, z) ∈ K := ⟨hσ, hz⟩
      simp [Set.indicator_of_mem hmem]
    · have hnot : (σ, z) ∉ K := fun h => hz h.2
      simp [Set.indicator_of_notMem hnot, hψ_supp z hz]
  have hint_G_space : Integrable (fun z => ∫ σ in (-1 : ℝ)..s, ψ z * G σ z) volume := by
    simp only [intervalIntegral.integral_of_le hs.1]
    have hswap_int : Integrable (Function.uncurry fun z σ => ψ z * G σ z)
        (volume.prod (volume.restrict (Ioc (-1 : ℝ) s))) := by
      rw [uIoc_of_le hs.1] at hprod_int
      exact hprod_int.swap
    exact hswap_int.integral_prod_left
  have hneg1_mem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
  have hU_diff_int : Integrable (fun z => ψ z * U (-1) z i - ψ z * U s z i) volume :=
    (hψU_int (-1) hneg1_mem).sub (hψU_int s hs)
  simp_rw [hb_formula]
  rw [integral_add hU_diff_int hint_G_space,
    integral_sub (hψU_int (-1) hneg1_mem) (hψU_int s hs),
    ← MeasureTheory.intervalIntegral_integral_swap hprod_int]
  -- Integrate by parts in `z` inside the time integral for each `σ ∈ uIcc (-1) s`
  have hibp : ∀ σ ∈ uIcc (-1 : ℝ) s,
      (∫ z : Space, ψ z * G σ z) =
        (∫ z : Space, lap ψ z * U σ z i) +
        (∑ j : Fin 3, ∫ z : Space, dx ψ j z * (U σ z j * U σ z i)) +
        (∫ z : Space, dx ψ i z * P₀ σ z) := by
    intro σ hσ
    have hσ0 : σ ∈ Icc (-1 : ℝ) 0 := huIcc hσ
    have hσI : σ ∈ I := hIsub hσ0
    have hUi_c2 : ContDiffOn ℝ 2 (fun z => U σ z i) (ball 0 (2 * R)) := fun z hz =>
      ((smooth_slice_contDiffAt hΩ hI (smooth_coord sol.velocity i)
        hσI (hB2R_sub hz)).of_le (by simp)).contDiffWithinAt
    have hUji_c1 : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun z => U σ z j * U σ z i) (ball 0 (2 * R)) :=
      fun j z hz =>
        ((smooth_slice_contDiffAt hΩ hI
          (smooth_mul (smooth_coord sol.velocity j) (smooth_coord sol.velocity i))
          hσI (hB2R_sub hz)).of_le (by simp)).contDiffWithinAt
    have hP₀_c1 : ContDiffOn ℝ 1 (P₀ σ) (ball 0 (2 * R)) := fun z hz =>
      ((smooth_slice_contDiffAt isOpen_ball hI hP₀_smooth hσI hz).of_le
        (by simp)).contDiffWithinAt
    have hlap_coord : ∀ z ∈ ball (0 : Space) (2 * R),
        (lap (U σ) z) i = lap (fun w => U σ w i) z := by
      intro z hz
      rw [lap, space_sum_apply]
      simp only [lap]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hUz2 : ContDiffAt ℝ 2 (U σ) z :=
        (smooth_slice_contDiffAt hΩ hI sol.velocity hσI (hB2R_sub hz)).of_le (by simp)
      have hev : (fun w => dx (U σ) j w i) =ᶠ[𝓝 z] dx (fun w => U σ w i) j := by
        filter_upwards [hUz2.eventually (by simp)] with w hw
        exact dx_space_coord (hw.differentiableAt (by norm_num)) j i
      rw [dx_space_coord (differentiableAt_dx_of_contDiffAt2 hUz2 j) j i, dx_congr_nhds hev j]
    have hG_expand : ∀ z : Space,
        ψ z * G σ z =
          ψ z * lap (fun w => U σ w i) z -
          (∑ j : Fin 3, ψ z * dx (fun w => U σ w j * U σ w i) j z) -
          ψ z * dx (P₀ σ) i z := by
      intro z
      by_cases hz : z ∈ ball (0 : Space) (2 * R)
      · dsimp [G, divOuter, grad]
        rw [hlap_coord z hz, mul_sub, mul_sub, Finset.mul_sum]
      · simp [hψ_B2R z hz]
    -- Integrability of the three pieces over `Space`
    have h1_int : Integrable (fun z => ψ z * lap (fun w => U σ w i) z) volume := by
      have hcont : Continuous (fun z => ψ z * lap (fun w => U σ w i) z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball (0 : Space) (2 * R)
        · have hl_s : smooth (fun τ w => lap (fun v => U τ v i) w) Ω I := by
            unfold lap; intro p hp
            exact ContDiffWithinAt.sum fun j _ =>
              smooth_dx hΩ hI (smooth_dx hΩ hI (smooth_coord sol.velocity i) j) j p hp
          exact hψ.continuous.continuousAt.mul
            (smooth_slice_contDiffAt hΩ hI hl_s hσI (hB2R_sub hz)).continuousAt
        · have hz_cb : z ∉ closedBall y ((4 / 5) * (R / 2)) :=
            fun h => hz (hcb_sub (closedBall_subset_closedBall (by linarith) h))
          have hev : (fun w => ψ w * lap (fun v => U σ v i) w) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with w hw
            simp [hψ_supp w hw]
          exact continuousAt_const.congr hev.symm
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall y ((4 / 5) * (R / 2))) fun z hz => by
            by_contra hnot; exact hz (by simp [hψ_supp z hnot]))
    have h2_int : ∀ j : Fin 3,
        Integrable (fun z => ψ z * dx (fun w => U σ w j * U σ w i) j z) volume := by
      intro j
      have hcont : Continuous (fun z => ψ z * dx (fun w => U σ w j * U σ w i) j z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball (0 : Space) (2 * R)
        · have hd_s : smooth (fun τ w => dx (fun v => U τ v j * U τ v i) j w) Ω I :=
            smooth_dx hΩ hI
              (smooth_mul (smooth_coord sol.velocity j) (smooth_coord sol.velocity i)) j
          exact hψ.continuous.continuousAt.mul
            (smooth_slice_contDiffAt hΩ hI hd_s hσI (hB2R_sub hz)).continuousAt
        · have hz_cb : z ∉ closedBall y ((4 / 5) * (R / 2)) :=
            fun h => hz (hcb_sub (closedBall_subset_closedBall (by linarith) h))
          have hev : (fun w => ψ w * dx (fun v => U σ v j * U σ v i) j w) =ᶠ[𝓝 z]
              fun _ => (0 : ℝ) := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with w hw
            simp [hψ_supp w hw]
          exact continuousAt_const.congr hev.symm
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall y ((4 / 5) * (R / 2))) fun z hz => by
            by_contra hnot; exact hz (by simp [hψ_supp z hnot]))
    have h3_int : Integrable (fun z => ψ z * dx (P₀ σ) i z) volume := by
      have hcont : Continuous (fun z => ψ z * dx (P₀ σ) i z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball (0 : Space) (2 * R)
        · exact hψ.continuous.continuousAt.mul
            (smooth_slice_contDiffAt isOpen_ball hI
              (smooth_dx isOpen_ball hI hP₀_smooth i) hσI hz).continuousAt
        · have hz_cb : z ∉ closedBall y ((4 / 5) * (R / 2)) :=
            fun h => hz (hcb_sub (closedBall_subset_closedBall (by linarith) h))
          have hev : (fun w => ψ w * dx (P₀ σ) i w) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with w hw
            simp [hψ_supp w hw]
          exact continuousAt_const.congr hev.symm
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall y ((4 / 5) * (R / 2))) fun z hz => by
            by_contra hnot; exact hz (by simp [hψ_supp z hnot]))
    simp_rw [hG_expand]
    have hsum2_int : Integrable (fun z => ∑ j : Fin 3, ψ z * dx (fun w => U σ w j * U σ w i) j z)
        volume := integrable_finsetSum Finset.univ fun j _ => h2_int j
    have hsub12_int : Integrable
        (fun z => ψ z * lap (fun w => U σ w i) z -
          ∑ j : Fin 3, ψ z * dx (fun w => U σ w j * U σ w i) j z) volume :=
      h1_int.sub hsum2_int
    rw [integral_sub hsub12_int h3_int, integral_sub h1_int hsum2_int,
      integral_finsetSum Finset.univ fun j _ => h2_int j]
    rw [integral_mul_lap_eq_lap_mul isOpen_ball hρ hcb_sub (hψ.of_le (by simp)) hψ_supp hUi_c2,
      integral_mul_dx_eq_neg_dx_mul isOpen_ball hρ hcb_sub (hψ.of_le (by simp)) hψ_ball hP₀_c1 i]
    have hsum_ibp :
        (∑ j : Fin 3, ∫ z : Space, ψ z * dx (fun w => U σ w j * U σ w i) j z) =
          -∑ j : Fin 3, ∫ z : Space, dx ψ j z * (U σ z j * U σ z i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact integral_mul_dx_eq_neg_dx_mul isOpen_ball hρ hcb_sub
        (hψ.of_le (by simp)) hψ_ball (hUji_c1 j) j
    rw [hsum_ibp]
    ring
  -- Now apply Hölder's inequality to each term!
  have hpq_32 : ((3 : ℝ) / 2).HolderConjugate 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hpq_3 : (3 : ℝ).HolderConjugate ((3 : ℝ) / 2) := hpq_32.symm
  -- Helper: bound `|∫ φ(z) * U(τ, z)_i|` by `‖φ‖_{L^{3/2}} * A`
  have hbound_U : ∀ {φ : Space → ℝ}, ContDiff ℝ ∞ φ →
      (∀ z, z ∉ closedBall y ((4 / 5) * (R / 2)) → φ z = 0) →
      ∀ τ ∈ Icc (-1 : ℝ) 0,
        |∫ z : Space, φ z * U τ z i| ≤
          (∫ z : Space, |φ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A := by
    intro φ hφ hφ_supp τ hτ
    obtain ⟨hintU, hmassU⟩ := hcrit τ hτ
    have hφ_B2R : ∀ z, z ∉ ball (0 : Space) (2 * R) → φ z = 0 := fun z hz =>
      hφ_supp z fun h => hz (hcb_sub (closedBall_subset_closedBall (by linarith) h))
    have hφ_cs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall y ((4 / 5) * (R / 2))) fun z hz => by
          by_contra hnot; exact hz (hφ_supp z hnot)
    have hUi_cont : ContinuousOn (fun z => U τ z i) (ball 0 (2 * R)) := fun z hz =>
      ((smooth_slice_contDiffAt hΩ hI (smooth_coord sol.velocity i)
        (hIsub hτ) (hB2R_sub hz)).continuousAt).continuousWithinAt
    have hUi_le : ∀ z : Space, |U τ z i| ^ (3 : ℝ) ≤ ‖U τ z‖ ^ 3 := by
      intro z
      simpa using (Real.rpow_le_rpow (abs_nonneg _) (coord_le_norm (U τ z) i) (by norm_num : (0:ℝ) ≤ 3))
    have hUi_int : IntegrableOn (fun z => |U τ z i| ^ (3 : ℝ)) (ball 0 (2 * R)) volume := by
      have hc : ContinuousOn (fun z => |U τ z i| ^ (3 : ℝ)) (ball 0 (2 * R)) :=
        (hUi_cont.abs).rpow_const fun _ _ => Or.inr (by norm_num)
      refine hintU.mono' (hc.aestronglyMeasurable measurableSet_ball) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hUi_le z
    have hpair := holder_pairing_bound measurableSet_ball hpq_32 hφ.continuous hφ_B2R hφ_cs
      (hUi_cont.aestronglyMeasurable measurableSet_ball) hUi_int
    have h1_32 : (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 := by norm_num
    rw [h1_32] at hpair
    have hU_rpow : (∫ z in ball 0 (2 * R), |U τ z i| ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) ≤ A := by
      have hm : (∫ z in ball 0 (2 * R), |U τ z i| ^ (3 : ℝ)) ≤ A ^ 3 :=
        (setIntegral_mono_on hUi_int hintU measurableSet_ball fun z _ => hUi_le z).trans hmassU
      calc
        (∫ z in ball 0 (2 * R), |U τ z i| ^ (3 : ℝ)) ^ (1 / (3 : ℝ))
            ≤ (A ^ 3) ^ (1 / (3 : ℝ)) :=
          Real.rpow_le_rpow
            (setIntegral_nonneg measurableSet_ball fun z _ => Real.rpow_nonneg (abs_nonneg _) _)
            hm (by norm_num)
        _ = A := by
          rw [← Real.rpow_natCast A 3, ← Real.rpow_mul hA]
          norm_num
    exact hpair.trans (mul_le_mul_of_nonneg_left hU_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _))
  -- Helper: bound `|∫ dx ψ j z * (U σ z j * U σ z i)|` by `‖dx ψ j‖_{L^3} * A²`
  have hdxψ_contDiff : ∀ j : Fin 3, ContDiff ℝ ∞ (dx ψ j) := fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff).comp
      (hψ.fderiv_right (m := ∞) (by simp))
  have hdxψ_supp : ∀ j : Fin 3, ∀ z, z ∉ closedBall y ((4 / 5) * (R / 2)) → dx ψ j z = 0 :=
    fun j => dx_zero_outside_closedBall hψ_supp j
  have hlapψ_contDiff : ContDiff ℝ ∞ (lap ψ) := by
    unfold lap
    exact ContDiff.sum fun j _ =>
      ((ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff).comp
        ((hdxψ_contDiff j).fderiv_right (m := ∞) (by simp))
  have hlapψ_supp : ∀ z, z ∉ closedBall y ((4 / 5) * (R / 2)) → lap ψ z = 0 :=
    lap_zero_outside_closedBall hψ_supp
  have hbound_UU : ∀ j : Fin 3, ∀ σ ∈ Icc (-1 : ℝ) 0,
      |∫ z : Space, dx ψ j z * (U σ z j * U σ z i)| ≤
        (∫ z : Space, |dx ψ j z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * A ^ 2 := by
    intro j σ hσ
    obtain ⟨hintU, hmassU⟩ := hcrit σ hσ
    have hφ_B2R : ∀ z, z ∉ ball (0 : Space) (2 * R) → dx ψ j z = 0 := fun z hz =>
      hdxψ_supp j z fun h => hz (hcb_sub (closedBall_subset_closedBall (by linarith) h))
    have hφ_cs : HasCompactSupport (dx ψ j) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall y ((4 / 5) * (R / 2))) fun z hz => by
          by_contra hnot; exact hz (hdxψ_supp j z hnot)
    have hUU_cont : ContinuousOn (fun z => U σ z j * U σ z i) (ball 0 (2 * R)) := fun z hz =>
      ((smooth_slice_contDiffAt hΩ hI
        (smooth_mul (smooth_coord sol.velocity j) (smooth_coord sol.velocity i))
        (hIsub hσ) (hB2R_sub hz)).continuousAt).continuousWithinAt
    have hUU_int : IntegrableOn (fun z => |U σ z j * U σ z i| ^ ((3 : ℝ) / 2))
        (ball 0 (2 * R)) volume := by
      have hc : ContinuousOn (fun z => |U σ z j * U σ z i| ^ ((3 : ℝ) / 2)) (ball 0 (2 * R)) :=
        (hUU_cont.abs).rpow_const fun _ _ => Or.inr (by norm_num)
      refine hintU.mono' (hc.aestronglyMeasurable measurableSet_ball) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact outerTensor_rpow_le_cube (U σ z) j i
    have hpair := holder_pairing_bound measurableSet_ball hpq_3 (hdxψ_contDiff j).continuous
      hφ_B2R hφ_cs (hUU_cont.aestronglyMeasurable measurableSet_ball) hUU_int
    have h1_32 : (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 := by norm_num
    rw [h1_32] at hpair
    have hUU_rpow :
        (∫ z in ball 0 (2 * R), |U σ z j * U σ z i| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤ A ^ 2 := by
      have hm : (∫ z in ball 0 (2 * R), |U σ z j * U σ z i| ^ ((3 : ℝ) / 2)) ≤ A ^ 3 :=
        (setIntegral_mono_on hUU_int hintU measurableSet_ball fun z _ =>
          outerTensor_rpow_le_cube (U σ z) j i).trans hmassU
      calc
        (∫ z in ball 0 (2 * R), |U σ z j * U σ z i| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)
            ≤ (A ^ 3) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow
            (setIntegral_nonneg measurableSet_ball fun z _ => Real.rpow_nonneg (abs_nonneg _) _)
            hm (by norm_num)
        _ = A ^ ((3 : ℝ) * ((2 : ℝ) / 3)) := by
          rw [← Real.rpow_natCast A 3, ← Real.rpow_mul hA]; push_cast; rfl
        _ = A ^ 2 := by
          norm_num
    exact hpair.trans (mul_le_mul_of_nonneg_left hUU_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _))
  -- Helper: bound `|∫ dx ψ i z * P₀ σ z|` by `‖dx ψ i‖_{L^3} * (9 C_{CZ} A²)`
  have hbound_P₀ : ∀ σ ∈ Icc (-1 : ℝ) 0,
      |∫ z : Space, dx ψ i z * P₀ σ z| ≤
        (∫ z : Space, |dx ψ i z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * (9 * cz.C_CZ * A ^ 2) := by
    intro σ hσ
    obtain ⟨hintP₀, hP₀_lp⟩ :=
      localRieszPressure_l3_2_bound cz hΩ hI hsub hIsub sol.velocity hcrit hA hσ
    have hφ_B2R : ∀ z, z ∉ ball (0 : Space) (2 * R) → dx ψ i z = 0 := fun z hz =>
      hdxψ_supp i z fun h => hz (hcb_sub (closedBall_subset_closedBall (by linarith) h))
    have hφ_cs : HasCompactSupport (dx ψ i) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall y ((4 / 5) * (R / 2))) fun z hz => by
          by_contra hnot; exact hz (hdxψ_supp i z hnot)
    have hP₀_cont : ContinuousOn (P₀ σ) (ball 0 (2 * R)) := fun z hz =>
      ((smooth_slice_contDiffAt isOpen_ball hI hP₀_smooth (hIsub hσ) hz).continuousAt).continuousWithinAt
    have hpair := holder_pairing_bound measurableSet_ball hpq_3 (hdxψ_contDiff i).continuous
      hφ_B2R hφ_cs (hP₀_cont.aestronglyMeasurable measurableSet_ball) hintP₀.integrableOn
    have h1_32 : (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 := by norm_num
    rw [h1_32] at hpair
    have hP₀_mono :
        (∫ z in ball 0 (2 * R), |P₀ σ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤
          9 * cz.C_CZ * A ^ 2 := by
      refine (Real.rpow_le_rpow
        (setIntegral_nonneg measurableSet_ball fun z _ => Real.rpow_nonneg (abs_nonneg _) _)
        (setIntegral_le_integral hintP₀
          (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _))
        (by norm_num)).trans hP₀_lp
    exact hpair.trans (mul_le_mul_of_nonneg_left hP₀_mono
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _))
  -- Combine triangle inequality on `U(-1) - U(s) + ∫_{-1}^s ...` using `s - (-1) ≤ 1`!
  let M_time : ℝ :=
    (∫ z : Space, |lap ψ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A +
    (∑ j : Fin 3, (∫ z : Space, |dx ψ j z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * A ^ 2 +
    (∫ z : Space, |dx ψ i z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * (9 * cz.C_CZ * A ^ 2)
  have hM_nonneg : 0 ≤ M_time := by
    dsimp [M_time]
    have h1 : 0 ≤ (∫ z : Space, |lap ψ z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * A :=
      mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _) hA
    have h2 : 0 ≤ (∑ j : Fin 3, (∫ z : Space, |dx ψ j z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * A ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        (sq_nonneg A)
    have h3 : 0 ≤ (∫ z : Space, |dx ψ i z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) * (9 * cz.C_CZ * A ^ 2) :=
      mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        (by nlinarith [cz.C_CZ_pos, sq_nonneg A])
    linarith
  have hG_slice_bound : ∀ σ ∈ Ioc (-1 : ℝ) s,
      ‖∫ z : Space, ψ z * G σ z‖ ≤ M_time := by
    intro σ hσ
    have hσ_uIcc : σ ∈ uIcc (-1 : ℝ) s := by
      rw [uIcc_of_le hs.1]; exact Ioc_subset_Icc_self hσ
    have hσ0 : σ ∈ Icc (-1 : ℝ) 0 := huIcc hσ_uIcc
    rw [Real.norm_eq_abs, hibp σ hσ_uIcc]
    have htri1 :
        |(∫ z : Space, lap ψ z * U σ z i) +
          (∑ j : Fin 3, ∫ z : Space, dx ψ j z * (U σ z j * U σ z i)) +
          (∫ z : Space, dx ψ i z * P₀ σ z)| ≤
        |∫ z : Space, lap ψ z * U σ z i| +
          (∑ j : Fin 3, |∫ z : Space, dx ψ j z * (U σ z j * U σ z i)|) +
          |∫ z : Space, dx ψ i z * P₀ σ z| := by
      have ha := abs_add_le
        ((∫ z : Space, lap ψ z * U σ z i) +
          (∑ j : Fin 3, ∫ z : Space, dx ψ j z * (U σ z j * U σ z i)))
        (∫ z : Space, dx ψ i z * P₀ σ z)
      have hb := abs_add_le
        (∫ z : Space, lap ψ z * U σ z i)
        (∑ j : Fin 3, ∫ z : Space, dx ψ j z * (U σ z j * U σ z i))
      have hc := Finset.abs_sum_le_sum_abs
        (fun j : Fin 3 => ∫ z : Space, dx ψ j z * (U σ z j * U σ z i)) Finset.univ
      linarith
    have hb1 := hbound_U hlapψ_contDiff hlapψ_supp σ hσ0
    have hb2 : (∑ j : Fin 3, |∫ z : Space, dx ψ j z * (U σ z j * U σ z i)|) ≤
        (∑ j : Fin 3, (∫ z : Space, |dx ψ j z| ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) * A ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hbound_UU j σ hσ0
    have hb3 := hbound_P₀ σ hσ0
    dsimp [M_time]
    linarith
  have htime_int_bound :
      |∫ σ in (-1 : ℝ)..s, ∫ z : Space, ψ z * G σ z| ≤ M_time := by
    rw [← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_time)
      fun σ hσ => by
        rw [uIoc_of_le hs.1] at hσ
        exact hG_slice_bound σ hσ
    have hlen : |s - (-1 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    calc
      ‖∫ σ in (-1 : ℝ)..s, ∫ z : Space, ψ z * G σ z‖ ≤ M_time * |s - (-1 : ℝ)| := h1
      _ ≤ M_time * 1 := mul_le_mul_of_nonneg_left hlen hM_nonneg
      _ = M_time := mul_one M_time
  have hU_neg1 := hbound_U hψ hψ_supp (-1) hneg1_mem
  have hU_s := hbound_U hψ hψ_supp s hs
  have htri_total :
      |(∫ z : Space, ψ z * U (-1) z i) - (∫ z : Space, ψ z * U s z i) +
          (∫ σ in (-1 : ℝ)..s, ∫ z : Space, ψ z * G σ z)| ≤
        |∫ z : Space, ψ z * U (-1) z i| + |∫ z : Space, ψ z * U s z i| +
          |∫ σ in (-1 : ℝ)..s, ∫ z : Space, ψ z * G σ z| := by
    have ha := abs_add_le
      ((∫ z : Space, ψ z * U (-1) z i) - (∫ z : Space, ψ z * U s z i))
      (∫ σ in (-1 : ℝ)..s, ∫ z : Space, ψ z * G σ z)
    have hb := abs_sub (∫ z : Space, ψ z * U (-1) z i) (∫ z : Space, ψ z * U s z i)
    linarith
  dsimp [M_time] at htime_int_bound
  linarith

end CriticalFlow.PressureAnalysis
