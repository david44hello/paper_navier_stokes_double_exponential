-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Pressure.Correction

@[expose] public section
noncomputable section

namespace CriticalFlow.PressureAnalysis

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Interval Pointwise

/-! ## Section 4: Harmonic radial averaging and the scale-uniform polynomial bound (6.1) -/

/-- Unnormalized smooth radial bump supported in `ball 0 (4/5) ⊂ ball 0 1`, constructed directly
from `ContDiffBumpBase.ofInnerProductSpace Space`. -/
def rawRadialBump (z : Space) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace Space).toFun 2 ((5 / 2 : ℝ) • z)

lemma rawRadialBump_contDiff : ContDiff ℝ ∞ rawRadialBump := by
  let B := ContDiffBumpBase.ofInnerProductSpace Space
  have hmap : ContDiff ℝ ∞ (fun z : Space => ((2 : ℝ), (5 / 2 : ℝ) • z)) :=
    contDiff_const.prodMk (contDiff_id.const_smul (5 / 2 : ℝ))
  have hcomp : ContDiffOn ℝ ∞ ((Function.uncurry B.toFun) ∘
      fun z : Space => ((2 : ℝ), (5 / 2 : ℝ) • z)) univ :=
    B.smooth.comp hmap.contDiffOn fun _ _ => ⟨by norm_num, trivial⟩
  exact contDiffOn_univ.1 hcomp

lemma rawRadialBump_nonneg (z : Space) : 0 ≤ rawRadialBump z :=
  ((ContDiffBumpBase.ofInnerProductSpace Space).mem_Icc 2 ((5 / 2 : ℝ) • z)).1

lemma rawRadialBump_radial {z₁ z₂ : Space} (h : ‖z₁‖ = ‖z₂‖) :
    rawRadialBump z₁ = rawRadialBump z₂ := by
  simp only [rawRadialBump, ContDiffBumpBase.ofInnerProductSpace, norm_smul, h]

lemma rawRadialBump_support_eq :
    Function.support rawRadialBump = ball (0 : Space) (4 / 5) := by
  let B := ContDiffBumpBase.ofInnerProductSpace Space
  have hsupp := B.support 2 (by norm_num)
  ext z
  have hz : rawRadialBump z ≠ 0 ↔ (5 / 2 : ℝ) • z ∈ Function.support (B.toFun 2) := Iff.rfl
  rw [Function.mem_support, hz, hsupp, mem_ball, mem_ball, dist_zero_right, dist_zero_right,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  constructor <;> intro h <;> linarith

lemma rawRadialBump_zero_of_not_mem_closedBall {z : Space}
    (hz : z ∉ closedBall (0 : Space) (4 / 5)) :
    rawRadialBump z = 0 := by
  have hz' : z ∉ Function.support rawRadialBump := by
    rw [rawRadialBump_support_eq]
    exact fun h => hz (ball_subset_closedBall h)
  simpa [Function.mem_support] using hz'

lemma rawRadialBump_hasCompactSupport : HasCompactSupport rawRadialBump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (4 / 5)) <| by
    rw [rawRadialBump_support_eq]
    exact ball_subset_closedBall

lemma rawRadialBump_integrable : Integrable rawRadialBump volume :=
  rawRadialBump_contDiff.continuous.integrable_of_hasCompactSupport rawRadialBump_hasCompactSupport

lemma rawRadialBump_integral_pos : 0 < ∫ z : Space, rawRadialBump z := by
  rw [integral_pos_iff_support_of_nonneg rawRadialBump_nonneg rawRadialBump_integrable,
    rawRadialBump_support_eq]
  exact measure_ball_pos volume (0 : Space) (by norm_num)

/-- Concrete smooth radial nonnegative kernel of integral `1` on `Space`, supported in
`closedBall 0 (4/5) ⊂ ball 0 1`. -/
def radialKernel (z : Space) : ℝ :=
  (∫ w : Space, rawRadialBump w)⁻¹ * rawRadialBump z

lemma radialKernel_contDiff : ContDiff ℝ ∞ radialKernel :=
  contDiff_const.mul rawRadialBump_contDiff

lemma radialKernel_nonneg (z : Space) : 0 ≤ radialKernel z :=
  mul_nonneg (inv_nonneg.2 rawRadialBump_integral_pos.le) (rawRadialBump_nonneg z)

lemma radialKernel_radial {z₁ z₂ : Space} (h : ‖z₁‖ = ‖z₂‖) :
    radialKernel z₁ = radialKernel z₂ := by
  simp only [radialKernel, rawRadialBump_radial h]

lemma radialKernel_zero_of_not_mem_closedBall {z : Space}
    (hz : z ∉ closedBall (0 : Space) (4 / 5)) :
    radialKernel z = 0 := by
  simp [radialKernel, rawRadialBump_zero_of_not_mem_closedBall hz]

lemma radialKernel_zero_of_not_mem_ball {z : Space}
    (hz : z ∉ ball (0 : Space) 1) :
    radialKernel z = 0 := by
  refine radialKernel_zero_of_not_mem_closedBall fun h => hz ?_
  rw [mem_closedBall, dist_zero_right] at h
  rw [mem_ball, dist_zero_right]
  linarith

lemma radialKernel_integral_eq_one : ∫ z : Space, radialKernel z = 1 := by
  simp only [radialKernel, MeasureTheory.integral_const_mul]
  exact inv_mul_cancel₀ rawRadialBump_integral_pos.ne'

lemma dx_zero_outside_closedBall {Ψ : Space → ℝ} {y : Space} {r : ℝ}
    (hsupp : ∀ w, w ∉ closedBall y r → Ψ w = 0) (i : Fin 3) :
    ∀ w, w ∉ closedBall y r → dx Ψ i w = 0 := by
  intro w hw
  have hev : Ψ =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with z hz using hsupp z hz
  rw [dx_congr_nhds hev i, dx_zero]

lemma lap_zero_outside_closedBall {Ψ : Space → ℝ} {y : Space} {r : ℝ}
    (hsupp : ∀ w, w ∉ closedBall y r → Ψ w = 0) :
    ∀ w, w ∉ closedBall y r → lap Ψ w = 0 := by
  intro w hw
  simp only [lap]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact dx_zero_outside_closedBall (dx_zero_outside_closedBall hsupp i) i w hw

lemma zero_outside_unit_ball_of_four_fifths {Ψ : Space → ℝ}
    (hsupp : ∀ w, w ∉ closedBall (0 : Space) (4 / 5) → Ψ w = 0) :
    ∀ w, w ∉ ball (0 : Space) 1 → Ψ w = 0 := by
  intro w hw
  refine hsupp w fun h => hw ?_
  rw [mem_closedBall, dist_zero_right] at h
  rw [mem_ball, dist_zero_right]
  linarith

/-! ### Compactly supported 3D integration by parts on `Space` -/

lemma continuous_dx_of_contDiff1 {H : Space → ℝ} (hH : ContDiff ℝ 1 H) (i : Fin 3) :
    Continuous (dx H i) :=
  ((ContinuousLinearMap.apply ℝ ℝ (direction i)).continuous).comp
    (hH.continuous_fderiv one_ne_zero)

/-- The integral over `Space` of a directional derivative of a `C^1` function vanishing outside
a closed ball is zero (proved via 1D FTC along `direction i` and `piFinSuccAbove` Fubini). -/
lemma integral_dx_eq_zero_of_compactSupport {H : Space → ℝ} {y : Space} {ρ : ℝ}
    (hρ : 0 < ρ) (hH : ContDiff ℝ 1 H)
    (hsupp : ∀ z, z ∉ closedBall y ρ → H z = 0) (i : Fin 3) :
    ∫ z : Space, dx H i z = 0 := by
  have hdx_supp : ∀ z, z ∉ closedBall y ρ → dx H i z = 0 :=
    dx_zero_outside_closedBall hsupp i
  have hdx_cont : Continuous (dx H i) := continuous_dx_of_contDiff1 hH i
  have hdx_cs : HasCompactSupport (dx H i) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y ρ) fun z hz => by
      by_contra hnot
      exact hz (hdx_supp z hnot)
  have hdx_int : Integrable (dx H i) volume :=
    hdx_cont.integrable_of_hasCompactSupport hdx_cs
  let e₁ : Space ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e₂ : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ Space := (e₁.trans e₂).symm
  have hmp : MeasurePreserving e volume volume :=
    ((PiLp.volume_preserving_ofLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i)).symm
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => dx H i (e p))
      (volume.prod volume) := by
    change Integrable ((dx H i) ∘ e) volume
    exact (hmp.integrable_comp_emb e.measurableEmbedding).2 hdx_int
  rw [← hmp.integral_comp' (dx H i)]
  change ∫ p : ℝ × (Fin 2 → ℝ), dx H i (e p) ∂(volume.prod volume) = 0
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
  dsimp only [Pi.zero_apply]
  let γ : ℝ → Space := fun t => e (t, w)
  have hγ_apply : ∀ t : ℝ, γ t = WithLp.toLp 2 (i.insertNth t w) := fun _ => rfl
  have hγ_aff : ∀ t : ℝ, γ t = γ 0 + t • direction i := by
    intro t
    ext j
    simp only [hγ_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, direction_apply]
    rcases eq_or_ne j i with rfl | hji
    · simp
    · rcases Fin.exists_succAbove_eq hji with ⟨k, rfl⟩
      have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
      simp [hne]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (direction i) t := by
    intro t
    have hfun : γ = fun τ => γ 0 + τ • direction i := funext hγ_aff
    rw [hfun]
    have hd := (hasDerivAt_const t (γ 0)).add ((hasDerivAt_id' t).smul_const (direction i))
    simpa only [Pi.add_def,zero_add,one_smul] using hd
  have hHγ_deriv : ∀ t : ℝ, HasDerivAt (fun τ => H (γ τ)) (dx H i (γ t)) t := by
    intro t
    have hHd : DifferentiableAt ℝ H (γ t) := (hH.differentiable one_ne_zero).differentiableAt
    have hc := hHd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    change HasDerivAt (fun τ => H (γ τ)) (dx H i (γ t)) t at hc
    exact hc
  let M : ℝ := ‖y‖ + ρ + 1
  have hM_pos : 0 < M := by
    have := norm_nonneg y
    linarith
  have hout : ∀ t : ℝ, M ≤ |t| → γ t ∉ closedBall y ρ := by
    intro t ht hmem
    rw [mem_closedBall, dist_eq_norm] at hmem
    have hcoord : |t| ≤ ‖γ t‖ := by
      have hci : (γ t) i = t := by simp [hγ_apply]
      simpa [hci] using coord_le_norm (γ t) i
    have htri : ‖γ t‖ ≤ ‖γ t - y‖ + ‖y‖ := by
      simpa [sub_add_cancel] using norm_add_le (γ t - y) y
    linarith
  have hcompl_zero : ∀ t : ℝ, t ∉ Ioc (-M) M → dx H i (γ t) = 0 := by
    intro t ht
    apply hdx_supp (γ t) (hout t ?_)
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  have hderiv_eq : ∀ t ∈ uIcc (-M) M, dx H i (γ t) = deriv (fun τ => H (γ τ)) t :=
    fun t _ => (hHγ_deriv t).deriv.symm
  have hcont_slice : Continuous (fun t => dx H i (γ t)) :=
    hdx_cont.comp (by
      have hfun : γ = fun τ => γ 0 + τ • direction i := funext hγ_aff
      rw [hfun]
      exact continuous_const.add (continuous_id.smul continuous_const))
  rw [intervalIntegral.integral_congr hderiv_eq,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (hHγ_deriv t).differentiableAt)
      (by
        have hfun_d : deriv (fun τ => H (γ τ)) = fun t => dx H i (γ t) :=
          funext fun t => (hHγ_deriv t).deriv
        rw [hfun_d]
        exact hcont_slice.intervalIntegrable _ _)]
  have hM1 : H (γ M) = 0 := hsupp (γ M) (hout M (by rw [abs_of_pos hM_pos]))
  have hM2 : H (γ (-M)) = 0 := hsupp (γ (-M)) (hout (-M) (by rw [abs_neg, abs_of_pos hM_pos]))
  rw [hM1, hM2, sub_self]

/-- Compactly supported 3D integration by parts on `Space`: if `ψ` is `C^1` and vanishes outside
`ball y ρ`, with `closedBall y ρ ⊆ Ω` (`IsOpen Ω`), and `g` is `C^1` on `Ω`, then
`∫ ψ · ∂_i g = - ∫ ∂_i ψ · g`. -/
theorem integral_mul_dx_eq_neg_dx_mul {Ω : Set Space} {y : Space} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hρ : 0 < ρ) (hsub : closedBall y ρ ⊆ Ω)
    {ψ g : Space → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : ∀ z, z ∉ ball y ρ → ψ z = 0)
    (hg : ContDiffOn ℝ 1 g Ω) (i : Fin 3) :
    (∫ z : Space, ψ z * dx g i z) = -∫ z : Space, dx ψ i z * g z := by
  classical
  let H : Space → ℝ := fun z => if z ∈ Ω then ψ z * g z else 0
  have hψ_cb : ∀ z, z ∉ closedBall y ρ → ψ z = 0 :=
    fun z hz => hsupp z fun h => hz (ball_subset_closedBall h)
  have hdxψ_cb : ∀ z, z ∉ closedBall y ρ → dx ψ i z = 0 :=
    dx_zero_outside_closedBall hψ_cb i
  have hH_cb : ∀ z, z ∉ closedBall y ρ → H z = 0 := by
    intro z hz
    simp only [H, hψ_cb z hz, zero_mul, ite_self]
  -- `H` is `C^1` everywhere on `Space` by covering `Space` with `Ω` and `(closedBall y ρ)ᶜ`
  have hH_c1_at : ∀ z : Space, ContDiffAt ℝ 1 H z := by
    intro z
    by_cases hz : z ∈ Ω
    · have hev : H =ᶠ[𝓝 z] fun w => ψ w * g w := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        simp [H, hw]
      exact (hψ.contDiffAt.mul (hg.contDiffAt (hΩ.mem_nhds hz))).congr_of_eventuallyEq hev
    · have hz_cb : z ∉ closedBall y ρ := fun h => hz (hsub h)
      have hev : H =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with w hw
        exact hH_cb w hw
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hH_c1 : ContDiff ℝ 1 H := contDiff_iff_contDiffAt.2 hH_c1_at
  -- Pointwise product rule everywhere on `Space`
  have hdxH : ∀ z : Space, dx H i z = dx ψ i z * g z + ψ z * dx g i z := by
    intro z
    by_cases hz : z ∈ Ω
    · have hev : H =ᶠ[𝓝 z] fun w => ψ w * g w := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        simp [H, hw]
      rw [dx_congr_nhds hev i]
      exact dx_mul ((hψ.differentiable one_ne_zero).differentiableAt)
        ((hg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero) i
    · have hz_cb : z ∉ closedBall y ρ := fun h => hz (hsub h)
      rw [dx_zero_outside_closedBall hH_cb i z hz_cb, hdxψ_cb z hz_cb, hψ_cb z hz_cb]
      ring
  -- Continuity and integrability of both summands on `Space`
  let F₁ : Space → ℝ := fun z => dx ψ i z * g z
  let F₂ : Space → ℝ := fun z => ψ z * dx g i z
  have hF₁_cont : Continuous F₁ := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ Ω
    · exact ((continuous_dx_of_contDiff1 hψ i).continuousAt).mul
        (hg.contDiffAt (hΩ.mem_nhds hz)).continuousAt
    · have hz_cb : z ∉ closedBall y ρ := fun h => hz (hsub h)
      have hev : F₁ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with w hw
        simp [F₁, hdxψ_cb w hw]
      exact continuousAt_const.congr hev.symm
  have hF₂_cont : Continuous F₂ := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ Ω
    · have hdxg_contAt : ContinuousAt (dx g i) z := by
        have hg_at := hg.contDiffAt (hΩ.mem_nhds hz)
        exact ((ContinuousLinearMap.apply ℝ ℝ (direction i)).continuous.continuousAt).comp
          (hg_at.continuousAt_fderiv one_ne_zero)
      exact hψ.continuous.continuousAt.mul hdxg_contAt
    · have hz_cb : z ∉ closedBall y ρ := fun h => hz (hsub h)
      have hev : F₂ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with w hw
        simp [F₂, hψ_cb w hw]
      exact continuousAt_const.congr hev.symm
  have hF₁_int : Integrable F₁ volume :=
    hF₁_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y ρ) fun z hz => by
        by_contra hnot; exact hz (by simp [F₁, hdxψ_cb z hnot]))
  have hF₂_int : Integrable F₂ volume :=
    hF₂_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y ρ) fun z hz => by
        by_contra hnot; exact hz (by simp [F₂, hψ_cb z hnot]))
  have hzero := integral_dx_eq_zero_of_compactSupport hρ hH_c1 hH_cb i
  have hsum : (fun z => dx H i z) = fun z => F₁ z + F₂ z := funext hdxH
  rw [hsum, integral_add hF₁_int hF₂_int] at hzero
  linarith

/-- Green's second identity for compactly supported `ψ`: `∫ ψ · Δ g = ∫ Δ ψ · g`. -/
lemma integral_mul_lap_eq_lap_mul {Ω : Set Space} {y : Space} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hρ : 0 < ρ) (hsub : closedBall y ρ ⊆ Ω)
    {ψ g : Space → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hsupp : ∀ z, z ∉ closedBall y ((4 / 5) * ρ) → ψ z = 0)
    (hg : ContDiffOn ℝ 2 g Ω) :
    (∫ z : Space, ψ z * lap g z) = ∫ z : Space, lap ψ z * g z := by
  have hsupp_ball : ∀ z, z ∉ ball y ρ → ψ z = 0 := by
    intro z hz
    refine hsupp z fun h => hz ?_
    rw [mem_closedBall] at h
    rw [mem_ball]
    linarith
  have hdxψ_supp_ball : ∀ i : Fin 3, ∀ z, z ∉ ball y ρ → dx ψ i z = 0 := by
    intro i z hz
    refine dx_zero_outside_closedBall hsupp i z fun h => hz ?_
    rw [mem_closedBall] at h
    rw [mem_ball]
    linarith
  have hdxψ_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (dx ψ i) := fun i =>
    ((ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff).comp
      (hψ.fderiv_right (m := 1) (by norm_num))
  have hdxg_c1 : ∀ i : Fin 3, ContDiffOn ℝ 1 (dx g i) Ω := by
    intro i z hz
    have hg_at : ContDiffAt ℝ 2 g z := hg.contDiffAt (hΩ.mem_nhds hz)
    exact (((ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.contDiffAt).comp z
      (hg_at.fderiv_right (m := 1) (by norm_num))).contDiffWithinAt
  -- Integrate each `i`-th term `ψ * dx (dx g i) i` by parts twice
  have hterm_int1 : ∀ i : Fin 3, Integrable (fun z => ψ z * dx (dx g i) i z) volume := by
    intro i
    have hcont : Continuous (fun z => ψ z * dx (dx g i) i z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Ω
      · have hd1 := (hdxg_c1 i).contDiffAt (hΩ.mem_nhds hz)
        have hc2 : ContinuousAt (dx (dx g i) i) z :=
          ((ContinuousLinearMap.apply ℝ ℝ (direction i)).continuous.continuousAt).comp
            (hd1.continuousAt_fderiv one_ne_zero)
        exact hψ.continuous.continuousAt.mul hc2
      · have hz_cb : z ∉ closedBall y ((4 / 5) * ρ) := by
          intro h; apply hz; apply hsub
          rw [mem_closedBall] at h ⊢; linarith
        have hev : (fun w => ψ w * dx (dx g i) i w) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with w hw
          simp [hsupp w hw]
        exact continuousAt_const.congr hev.symm
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall y ((4 / 5) * ρ)) fun z hz => by
          by_contra hnot; exact hz (by simp [hsupp z hnot]))
  have hterm_int2 : ∀ i : Fin 3, Integrable (fun z => dx (dx ψ i) i z * g z) volume := by
    intro i
    have hsupp2 := dx_zero_outside_closedBall (dx_zero_outside_closedBall hsupp i) i
    have hcont : Continuous (fun z => dx (dx ψ i) i z * g z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Ω
      · exact (continuous_dx_of_contDiff1 (hdxψ_c1 i) i).continuousAt.mul
          (hg.contDiffAt (hΩ.mem_nhds hz)).continuousAt
      · have hz_cb : z ∉ closedBall y ((4 / 5) * ρ) := by
          intro h; apply hz; apply hsub
          rw [mem_closedBall] at h ⊢; linarith
        have hev : (fun w => dx (dx ψ i) i w * g w) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with w hw
          simp [hsupp2 w hw]
        exact continuousAt_const.congr hev.symm
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall y ((4 / 5) * ρ)) fun z hz => by
          by_contra hnot; exact hz (by simp [hsupp2 z hnot]))
  simp only [lap, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun i _ => hterm_int1 i,
    integral_finsetSum Finset.univ fun i _ => hterm_int2 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_dx_eq_neg_dx_mul hΩ hρ hsub (hψ.of_le (by norm_num)) hsupp_ball (hdxg_c1 i) i]
  have hcomm_mul : (fun z => dx ψ i z * dx g i z) = fun z => dx ψ i z * dx g i z := rfl
  rw [integral_mul_dx_eq_neg_dx_mul hΩ hρ hsub (hdxψ_c1 i) (hdxψ_supp_ball i)
    (hg.of_le (by norm_num)) i, neg_neg]

/-! ### Rescaled averaging kernel derivatives and `L^{3/2}` / `L^3` scaling -/

/-- Shifted and rescaled test function `z ↦ Ψ (ρ⁻¹ • (y - z))`. -/
def scaledShift (ρ : ℝ) (Ψ : Space → ℝ) (y z : Space) : ℝ :=
  Ψ (ρ⁻¹ • (y - z))

lemma scaledShift_contDiff (ρ : ℝ) {Ψ : Space → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (y : Space) :
    ContDiff ℝ ∞ (scaledShift ρ Ψ y) :=
  hΨ.comp ((contDiff_const.sub contDiff_id).const_smul ρ⁻¹)

lemma scaledShift_zero_outside_closedBall {ρ : ℝ} (hρ : 0 < ρ) {Ψ : Space → ℝ}
    (hsupp : ∀ w, w ∉ closedBall (0 : Space) (4 / 5) → Ψ w = 0) (y : Space) :
    ∀ z, z ∉ closedBall y ((4 / 5) * ρ) → scaledShift ρ Ψ y z = 0 := by
  intro z hz
  refine hsupp (ρ⁻¹ • (y - z)) fun h => hz ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)] at h
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  have h1 : ‖y - z‖ ≤ ρ * (4 / 5) := (inv_mul_le_iff₀ hρ).1 h
  linarith

lemma scaledShift_zero_outside_ball {ρ : ℝ} (hρ : 0 < ρ) {Ψ : Space → ℝ}
    (hsupp : ∀ w, w ∉ closedBall (0 : Space) (4 / 5) → Ψ w = 0) (y : Space) :
    ∀ z, z ∉ ball y ρ → scaledShift ρ Ψ y z = 0 := by
  intro z hz
  refine scaledShift_zero_outside_closedBall hρ hsupp y z fun h => hz ?_
  rw [mem_closedBall] at h
  rw [mem_ball]
  linarith

lemma scaledShift_dx (ρ : ℝ) {Ψ : Space → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (y : Space) (j : Fin 3) (z : Space) :
    dx (scaledShift ρ Ψ y) j z = (-ρ⁻¹) * scaledShift ρ (dx Ψ j) y z := by
  have haff : (fun w : Space => ρ⁻¹ • (y - w)) = fun w => ρ⁻¹ • y + (-ρ⁻¹) • w := by
    ext w
    rw [sub_eq_add_neg, smul_add, smul_neg, ← neg_smul]
  change dx (fun w => Ψ (ρ⁻¹ • (y - w))) j z = _
  have hcomp : (fun w => Ψ (ρ⁻¹ • (y-w))) = (fun w => Ψ (ρ⁻¹ • y + (-ρ⁻¹) • w)) :=
    funext fun w => congrArg Ψ (congrFun haff w)
  rw [hcomp]
  have hd : DifferentiableAt ℝ Ψ (ρ⁻¹ • y + (-ρ⁻¹) • z) :=
    (hΨ.differentiable (by simp)).differentiableAt
  rw [rescale_dx hd j, smul_eq_mul]
  unfold scaledShift
  exact congrArg (fun u => -ρ⁻¹ * dx Ψ j u) (congrFun haff z).symm

lemma scaledShift_lap (ρ : ℝ) {Ψ : Space → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (y : Space) (z : Space) :
    lap (scaledShift ρ Ψ y) z = (ρ⁻¹ ^ 2) * scaledShift ρ (lap Ψ) y z := by
  simp only [lap, scaledShift]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : dx (scaledShift ρ Ψ y) j = fun w => (-ρ⁻¹) • scaledShift ρ (dx Ψ j) y w := by
    ext w; simpa [smul_eq_mul] using scaledShift_dx ρ hΨ y j w
  have hdxΨ : ContDiff ℝ ∞ (dx Ψ j) :=
    ((ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff).comp
      (hΨ.fderiv_right (m := ∞) (by simp))
  rw [h1, dx_const_smul (-ρ⁻¹)
    (((scaledShift_contDiff ρ hdxΨ y).differentiable (by simp)).differentiableAt) j,
    scaledShift_dx ρ hdxΨ y j z]
  simp only [smul_eq_mul, scaledShift]
  ring

/-- Exact `L^p` Haar rescaling identity on `Space = ℝ³`:
`(∫ z, |c * Ψ(ρ⁻¹ • (y - z))|^p)^{1/p} = |c| * ρ^{3/p} * ‖Ψ‖_{L^p}`. -/
lemma scaledShift_lp_eq {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) {p : ℝ} (hp : 0 < p)
    (Ψ : Space → ℝ) (y : Space) :
    (∫ z : Space, |c * scaledShift ρ Ψ y z| ^ p) ^ (1 / p) =
      |c| * ρ ^ ((3 : ℝ) / p) * (∫ w : Space, |Ψ w| ^ p) ^ (1 / p) := by
  have hfin : Module.finrank ℝ Space = 3 := by simp
  have hpull : ∀ z : Space,
      |c * scaledShift ρ Ψ y z| ^ p = |c| ^ p * |Ψ (ρ⁻¹ • (y - z))| ^ p := by
    intro z
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    rfl
  simp_rw [hpull, MeasureTheory.integral_const_mul]
  have htrans : (∫ z : Space, |Ψ (ρ⁻¹ • (y - z))| ^ p) =
      ∫ v : Space, |Ψ (ρ⁻¹ • v)| ^ p := by
    let f : Space → ℝ := fun v => |Ψ (ρ⁻¹ • v)| ^ p
    exact integral_sub_left_eq_self f volume y
  rw [htrans, Measure.integral_comp_inv_smul_of_nonneg volume (fun w : Space => |Ψ w| ^ p) hρ.le,
    hfin, smul_eq_mul]
  have hnn_int : 0 ≤ ∫ w : Space, |Ψ w| ^ p :=
    integral_nonneg fun w => Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
      (mul_nonneg (pow_nonneg hρ.le 3) hnn_int),
    Real.mul_rpow (pow_nonneg hρ.le 3) hnn_int,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one,
    ← Real.rpow_natCast ρ 3, ← Real.rpow_mul hρ.le]
  push_cast
  ring_nf

end CriticalFlow.PressureAnalysis
