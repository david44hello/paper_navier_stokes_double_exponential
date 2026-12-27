-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Definitions
public import CriticalFlow.Epoch

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! # Section 2.1: Calderón mild splitting and energy bounds

This module formalizes the reduction from a solenoidal bounded truncation `f_low`
of the initial slice `u (-1)` to the Calderón mild splitting `u = v + w`, proving:
1. Generic integral Grönwall inequality directly from Mathlib (`genericGronwall`).
2. Initial `L²` convergence `w s → u (-1) - f_low` as `s → -1⁺`.
3. Energy and gradient dissipation bound `≤ C * H` for `w = u - v`, both on `Icc (-1) 0`
   (yielding `splitEnergy u a₀ (C * H)`) and on the open-top slab `Ico (-1) 0` for Section 7.
4. Space-time interpolation bound `∫∫ ‖w‖^(10/3) ≤ C * H^(5/3)` on `Ioo (-1) 0`.
5. Critical `L³` initial slice control `tailEnergy f a ≤ cubeMass f univ / a`.
-/

/-- Output specification of the solenoidal truncation construction for an initial slice `f`
at speed threshold `a` with truncation constant `Ctr`. -/
structure SolenoidalTruncationData (f f_low : Space → Space) (a Ctr : ℝ) : Prop where
  measurable : Measurable f_low
  memLp : MemLp f_low 2 volume
  ae_bound : ∀ᵐ x ∂volume, ‖f_low x‖ ≤ Ctr * a
  solenoidal : SolenoidalDist f_low
  err_bound : energy (f - f_low) univ ≤ Ctr * tailEnergy f a

/-! ## Explicit universal named textbook inputs -/

/-- Generic integral Grönwall inequality on a compact interval `[t₁, t₂]`. -/
def GenericGronwall : Prop :=
  ∀ (t₁ t₂ A K : ℝ) (E : ℝ → ℝ),
    t₁ ≤ t₂ → 0 ≤ A → 0 ≤ K →
    ContinuousOn E (Icc t₁ t₂) →
    (∀ t ∈ Icc t₁ t₂, 0 ≤ E t ∧ E t ≤ A + K * ∫ s in Ioo t₁ t, E s) →
    ∀ t ∈ Icc t₁ t₂,
      A + K * (∫ s in Ioo t₁ t, E s) ≤ A * Real.exp (K * (t - t₁)) ∧
      E t ≤ A * Real.exp (K * (t - t₁))

/-- Proof of `GenericGronwall` directly from Mathlib's ODE Grönwall inequality and FTC. -/
theorem genericGronwall : GenericGronwall := by
  intro t₁ t₂ A K E ht₁₂ hA hK hcont hE t ht
  let f : ℝ → ℝ := fun u => A + K * ∫ s in t₁..u, E s
  have hEq : ∀ u ∈ Icc t₁ t₂, (∫ s in Ioo t₁ u, E s) = ∫ s in t₁..u, E s := by
    intro u hu
    rw [intervalIntegral.integral_of_le hu.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hf_nonneg : ∀ u ∈ Icc t₁ t₂, 0 ≤ f u := by
    intro u hu
    dsimp [f]
    rw [← hEq u hu]
    refine add_nonneg hA (mul_nonneg hK ?_)
    exact setIntegral_nonneg measurableSet_Ioo fun s hs =>
      (hE s ⟨hs.1.le, hs.2.le.trans hu.2⟩).1
  have hInt : ∀ u ∈ Icc t₁ t₂, IntervalIntegrable E volume t₁ u := by
    intro u hu
    exact (hcont.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
  have hf_cont : ContinuousOn f (Icc t₁ t₂) := by
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    have hIntOn : IntegrableOn E (uIcc t₁ t₂) volume := by
      rw [uIcc_of_le ht₁₂]
      exact hcont.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hIntOn
    simpa [uIcc_of_le ht₁₂] using hprim
  have hf_deriv : ∀ u ∈ Ico t₁ t₂, HasDerivWithinAt f (K * E u) (Ici u) u := by
    intro u hu
    have hIcc_mem : Icc t₁ t₂ ∈ 𝓝[>] u := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio t₂, Iio_mem_nhds hu.2, ?_⟩
      intro z hz
      exact ⟨hu.1.trans hz.2.le, hz.1.le⟩
    have hcu : ContinuousWithinAt E (Ioi u) u :=
      (hcont u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin hIcc_mem
    have hmeas : StronglyMeasurableAtFilter E (𝓝[>] u) :=
      ⟨Icc t₁ t₂, hIcc_mem, hcont.aestronglyMeasurable measurableSet_Icc⟩
    have hdu := intervalIntegral.integral_hasDerivWithinAt_right
      (hInt u ⟨hu.1, hu.2.le⟩) (s := Ici u) (t := Ioi u) hmeas hcu
    simpa [f] using (hdu.const_mul K).const_add A
  have hf_a : ‖f t₁‖ ≤ A := by
    simp [f, abs_of_nonneg hA]
  have hf_bound : ∀ u ∈ Ico t₁ t₂, ‖K * E u‖ ≤ K * ‖f u‖ + 0 := by
    intro u hu
    have hu' : u ∈ Icc t₁ t₂ := ⟨hu.1, hu.2.le⟩
    have hEu := hE u hu'
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK hEu.1),
      Real.norm_eq_abs, abs_of_nonneg (hf_nonneg u hu'), add_zero]
    refine mul_le_mul_of_nonneg_left ?_ hK
    simpa [f, hEq u hu'] using hEu.2
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_deriv hf_a hf_bound t ht
  rw [gronwallBound_ε0, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg t ht)] at hgron
  have hft : A + K * (∫ s in Ioo t₁ t, E s) ≤ A * Real.exp (K * (t - t₁)) := by
    simpa [f, hEq t ht] using hgron
  exact ⟨hft, (hE t ht).2.trans hft⟩

/-! ## Product-measure helpers on `ℝ × Space` -/

theorem integrable_prod_of_integrableOn {E : Type} [NormedAddCommGroup E]
    {S : Set ℝ} {F : ℝ × Space → E} (h : IntegrableOn F (S ×ˢ univ) volume) :
    Integrable F ((volume.restrict S).prod volume) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ Space, ← Measure.prod_restrict,
    Measure.restrict_univ] at h
  exact h

theorem setIntegral_prod_univ {S : Set ℝ} {F : ℝ × Space → ℝ}
    (h : IntegrableOn F (S ×ˢ univ) volume) :
    (∫ z in S ×ˢ (univ : Set Space), F z) = ∫ s in S, ∫ x : Space, F (s, x) := by
  rw [Measure.volume_eq_prod ℝ Space,
    setIntegral_prod F (by rwa [← Measure.volume_eq_prod ℝ Space])]
  simp [Measure.restrict_univ]

theorem setLIntegral_prod_univ {S : Set ℝ} {F : ℝ × Space → ℝ≥0∞}
    (h : AEMeasurable F (volume.restrict (S ×ˢ univ))) :
    (∫⁻ z in S ×ˢ (univ : Set Space), F z) = ∫⁻ s in S, ∫⁻ x : Space, F (s, x) := by
  rw [Measure.volume_eq_prod ℝ Space,
    setLIntegral_prod F (by rwa [← Measure.volume_eq_prod ℝ Space])]
  simp [Measure.restrict_univ]

theorem setLIntegral_prod_univ_symm {S : Set ℝ} {F : ℝ × Space → ℝ≥0∞}
    (h : AEMeasurable F (volume.restrict (S ×ˢ univ))) :
    (∫⁻ z in S ×ˢ (univ : Set Space), F z) = ∫⁻ x : Space, ∫⁻ s in S, F (s, x) := by
  rw [Measure.volume_eq_prod ℝ Space,
    setLIntegral_prod_symm F (by rwa [← Measure.volume_eq_prod ℝ Space])]
  simp [Measure.restrict_univ]

/-! ## Regularity, `L²` continuity, and Euclidean convective algebra -/

theorem ClassicalFlow.smoothFiniteEnergy_u {u : Velocity} {p : Pressure} {I : Set ℝ}
    (hu : ClassicalFlow u p I) : SmoothFiniteEnergy u I :=
  ⟨hu.velocity, hu.u_energy⟩

theorem ClassicalFlow.smoothFiniteEnergy_p {u : Velocity} {p : Pressure} {I : Set ℝ}
    (hu : ClassicalFlow u p I) : SmoothFiniteEnergy p I :=
  ⟨hu.pressure, hu.p_energy⟩

theorem SmoothFiniteEnergy.mono_Icc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {I : Set ℝ} (hv : SmoothFiniteEnergy v I) (hI : UniqueDiffOn ℝ I)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hsub : Icc t₁ t₂ ⊆ I) :
    SmoothFiniteEnergy v (Icc t₁ t₂) := by
  refine ⟨hv.1.mono (prod_mono hsub Subset.rfl), ?_⟩
  intro J hJ hJsub j
  rcases hv.2 J hJ (hJsub.trans hsub) j with ⟨B, hB⟩
  refine ⟨B, fun t ht => ?_⟩
  have hU₁ : UniqueDiffOn ℝ (Icc t₁ t₂ ×ˢ (univ : Set Space)) :=
    (uniqueDiffOn_Icc ht₁₂).prod uniqueDiffOn_univ
  have hU₂ : UniqueDiffOn ℝ (I ×ˢ (univ : Set Space)) := hI.prod uniqueDiffOn_univ
  have hcd_j : ContDiffOn ℝ j (Function.uncurry v) (I ×ˢ univ) :=
    hv.1.of_le (by simp)
  have heq : (fun x : Space =>
      iteratedFDerivWithin ℝ j (Function.uncurry v) (Icc t₁ t₂ ×ˢ univ) (t, x)) =
      (fun x : Space =>
      iteratedFDerivWithin ℝ j (Function.uncurry v) (I ×ˢ univ) (t, x)) := by
    ext x
    exact congrFun (congrArg DFunLike.coe
      (iteratedFDerivWithin_subset (n := j) (prod_mono hsub Subset.rfl) hU₁ hU₂
        hcd_j ⟨hJsub ht, trivial⟩)) _
  rw [heq]
  exact hB t ht

theorem SmoothFiniteEnergy.sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → Space → E} {I : Set ℝ} (hf : SmoothFiniteEnergy f I)
    (hg : SmoothFiniteEnergy g I) (hI : UniqueDiffOn ℝ I) :
    SmoothFiniteEnergy (f - g) I := by
  have hunc : Function.uncurry (f - g) = Function.uncurry f - Function.uncurry g := by
    ext ⟨t, x⟩; rfl
  refine ⟨hf.1.sub hg.1, ?_⟩
  intro J hJ hJI j
  rcases hf.2 J hJ hJI j with ⟨B₁, hB₁⟩
  rcases hg.2 J hJ hJI j with ⟨B₂, hB₂⟩
  refine ⟨B₁ + B₂, fun t ht => ?_⟩
  have hIU : UniqueDiffOn ℝ (I ×ˢ (univ : Set Space)) := hI.prod uniqueDiffOn_univ
  have hfj : ContDiffOn ℝ j (Function.uncurry f) (I ×ˢ univ) :=
    hf.1.of_le (by simp)
  have hgj : ContDiffOn ℝ j (Function.uncurry g) (I ×ˢ univ) :=
    hg.1.of_le (by simp)
  have heq : (fun x : Space =>
      iteratedFDerivWithin ℝ j (Function.uncurry (f - g)) (I ×ˢ univ) (t, x)) =
      (fun x : Space =>
        iteratedFDerivWithin ℝ j (Function.uncurry f) (I ×ˢ univ) (t, x) -
        iteratedFDerivWithin ℝ j (Function.uncurry g) (I ×ˢ univ) (t, x)) := by
    ext x m
    have hz : (t, x) ∈ I ×ˢ (univ : Set Space) := ⟨hJI ht, trivial⟩
    rw [hunc]
    exact congrFun (congrArg DFunLike.coe
      (iteratedFDerivWithin_sub_apply (i := j)
        (hfj.contDiffWithinAt hz) (hgj.contDiffWithinAt hz) hIU hz)) m
  rw [heq]
  calc eLpNorm (fun x : Space =>
        iteratedFDerivWithin ℝ j (Function.uncurry f) (I ×ˢ univ) (t, x) -
        iteratedFDerivWithin ℝ j (Function.uncurry g) (I ×ˢ univ) (t, x)) 2 volume
      ≤ eLpNorm (fun x : Space =>
          iteratedFDerivWithin ℝ j (Function.uncurry f) (I ×ˢ univ) (t, x)) 2 volume +
        eLpNorm (fun x : Space =>
          iteratedFDerivWithin ℝ j (Function.uncurry g) (I ×ˢ univ) (t, x)) 2 volume :=
        eLpNorm_sub_le (by norm_num)
    _ ≤ (B₁ : ℝ≥0∞) + B₂ := add_le_add (hB₁ t ht) (hB₂ t ht)
    _ = ↑(B₁ + B₂) := by simp

theorem SmoothFiniteEnergy.contDiff_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {I : Set ℝ} (hv : SmoothFiniteEnergy v I) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ ∞ (v t) := by
  have hemb : ContDiff ℝ ∞ (fun x : Space => (t, x)) := contDiff_const.prodMk contDiff_id
  have hmaps : MapsTo (fun x : Space => (t, x)) univ (I ×ˢ univ) := fun _ _ => ⟨ht, trivial⟩
  simpa [Function.comp_def] using hv.1.comp_contDiff hemb fun x => hmaps (mem_univ x)

theorem SmoothFiniteEnergy.memLp_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {I : Set ℝ} (hv : SmoothFiniteEnergy v I) {t : ℝ} (ht : t ∈ I) :
    MemLp (v t) 2 volume := by
  rcases hv.2 {t} isCompact_singleton (singleton_subset_iff.mpr ht) 0 with ⟨B, hB⟩
  have hBt := hB t (mem_singleton t)
  have hmeas_v : AEStronglyMeasurable (v t) volume :=
    (hv.contDiff_slice ht).continuous.aestronglyMeasurable
  have hmeas_0 : AEStronglyMeasurable
      (fun x : Space => iteratedFDerivWithin ℝ 0 (Function.uncurry v) (I ×ˢ univ) (t, x))
      volume :=
    aestronglyMeasurable_of_eLpNorm_lt_top (hBt.trans_lt ENNReal.coe_lt_top)
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  have hnorm : eLpNorm (v t) 2 volume =
      eLpNorm (fun x : Space =>
        iteratedFDerivWithin ℝ 0 (Function.uncurry v) (I ×ˢ univ) (t, x)) 2 volume := by
    refine eLpNorm_congr_norm_ae hmeas_v hmeas_0 (Eventually.of_forall fun x => ?_)
    simp [norm_iteratedFDerivWithin_zero]
  rw [hnorm]
  exact hBt.trans_lt ENNReal.coe_lt_top

theorem SmoothFiniteEnergy.integrable_sq_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {I : Set ℝ} (hv : SmoothFiniteEnergy v I) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun x : Space => ‖v t x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (hv.memLp_slice ht).aestronglyMeasurable).mp
    (hv.memLp_slice ht)

theorem energy_univ_nonneg (g : Space → Space) : 0 ≤ energy g univ :=
  setIntegral_nonneg MeasurableSet.univ fun x _ => sq_nonneg ‖g x‖

theorem energy_univ_eq_eLpNorm_sq {g : Space → Space} (hg : MemLp g 2 volume) :
    energy g univ = (eLpNorm g 2 volume).toReal ^ 2 := by
  have hg_int : Integrable (fun x : Space => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have h1 : energy g univ = (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ 2)).toReal := by
    rw [energy, Measure.restrict_univ,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        hg_int.aestronglyMeasurable]
  have h2 : (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ 2)) = ∫⁻ x : Space, ‖g x‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun x => ?_
    rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    simp
  have h3 : eLpNorm g 2 volume = (∫⁻ x : Space, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable
  have h4 : (eLpNorm g 2 volume) ^ (2 : ℝ) = ∫⁻ x : Space, ‖g x‖ₑ ^ (2 : ℝ) := by
    rw [h3, ← ENNReal.rpow_mul]
    norm_num
  rw [h1, h2, ← h4, ← ENNReal.toReal_rpow, Real.rpow_two]

theorem tendsto_energy_of_tendsto_eLpNorm_sub {α : Type*} {l : Filter α}
    {g : α → Space → Space} {g₀ : Space → Space}
    (hg₀ : MemLp g₀ 2 volume) (hg : ∀ᶠ s in l, MemLp (g s) 2 volume)
    (htend : Tendsto (fun s => eLpNorm (g s - g₀) 2 volume) l (𝓝 0)) :
    Tendsto (fun s => energy (g s) univ) l (𝓝 (energy g₀ univ)) := by
  have h_toReal : Tendsto (fun s => (eLpNorm (g s - g₀) 2 volume).toReal) l (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    simpa [Function.comp_def] using hcomp
  have h_dist : Tendsto (fun s => |(eLpNorm (g s) 2 volume).toReal -
      (eLpNorm g₀ 2 volume).toReal|) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h_toReal
    filter_upwards [hg] with s hgs
    have hfin_s : eLpNorm (g s) 2 volume ≠ ⊤ :=
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mp hgs).ne
    have hfin_0 : eLpNorm g₀ 2 volume ≠ ⊤ :=
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mp hg₀).ne
    have hfin_d : eLpNorm (g s - g₀) 2 volume ≠ ⊤ :=
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mp (hgs.sub hg₀)).ne
    have hle1 : eLpNorm (g s) 2 volume ≤ eLpNorm g₀ 2 volume + eLpNorm (g s - g₀) 2 volume := by
      have heq : g s = g₀ + (g s - g₀) := by abel
      nth_rw 1 [heq]
      exact eLpNorm_add_le (by norm_num)
    have hle2 : eLpNorm g₀ 2 volume ≤ eLpNorm (g s) 2 volume + eLpNorm (g s - g₀) 2 volume := by
      have heq : g₀ = g s - (g s - g₀) := by abel
      nth_rw 1 [heq]
      exact eLpNorm_sub_le (by norm_num)
    have hr1 : (eLpNorm (g s) 2 volume).toReal ≤
        (eLpNorm g₀ 2 volume).toReal + (eLpNorm (g s - g₀) 2 volume).toReal := by
      rw [← ENNReal.toReal_add hfin_0 hfin_d]
      exact (ENNReal.toReal_le_toReal hfin_s (ENNReal.add_ne_top.mpr ⟨hfin_0, hfin_d⟩)).mpr hle1
    have hr2 : (eLpNorm g₀ 2 volume).toReal ≤
        (eLpNorm (g s) 2 volume).toReal + (eLpNorm (g s - g₀) 2 volume).toReal := by
      rw [← ENNReal.toReal_add hfin_s hfin_d]
      exact (ENNReal.toReal_le_toReal hfin_0 (ENNReal.add_ne_top.mpr ⟨hfin_s, hfin_d⟩)).mpr hle2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h_norm : Tendsto (fun s => (eLpNorm (g s) 2 volume).toReal) l
      (𝓝 (eLpNorm g₀ 2 volume).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using h_dist
  have h_sq : Tendsto (fun s => (eLpNorm (g s) 2 volume).toReal ^ 2) l
      (𝓝 ((eLpNorm g₀ 2 volume).toReal ^ 2)) := h_norm.pow 2
  rw [energy_univ_eq_eLpNorm_sq hg₀]
  refine h_sq.congr' ?_
  filter_upwards [hg] with s hgs
  exact (energy_univ_eq_eLpNorm_sq hgs).symm

theorem norm_direction_split (i : Fin 3) : ‖direction i‖ = 1 := by
  simp [direction]

theorem gradSq_nonneg_split (g : Space → Space) (x : Space) : 0 ≤ gradSq g x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem SmoothFiniteEnergy.dx_eq_fderivWithin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {I : Set ℝ} (hv : SmoothFiniteEnergy v I) (_hI : UniqueDiffOn ℝ I)
    {t : ℝ} (ht : t ∈ I) (i : Fin 3) (x : Space) :
    dx (v t) i x =
      fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x) ((0 : ℝ), direction i) := by
  have hz : (t, x) ∈ I ×ˢ (univ : Set Space) := ⟨ht, trivial⟩
  have hdiff : DifferentiableWithinAt ℝ (Function.uncurry v) (I ×ˢ univ) (t, x) :=
    (hv.1.differentiableOn (by simp)) (t, x) hz
  have hF : HasFDerivWithinAt (Function.uncurry v)
      (fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)) (I ×ˢ univ) (t, x) :=
    hdiff.hasFDerivWithinAt
  let L : Space →L[ℝ] ℝ × Space := ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ Space)
  have hemb : HasFDerivAt (fun y : Space => (t, y)) L x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hmaps : MapsTo (fun y : Space => (t, y)) univ (I ×ˢ univ) := fun _ _ => ⟨ht, trivial⟩
  have hcomp : HasFDerivAt (v t)
      ((fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)).comp L) x := by
    rw [← hasFDerivWithinAt_univ]
    exact hF.comp x hemb.hasFDerivWithinAt hmaps
  rw [dx, hcomp.fderiv]
  rfl

theorem SmoothFiniteEnergy.gradSq_le_three_mul_fderivWithin {v : Velocity} {I : Set ℝ}
    (hv : SmoothFiniteEnergy v I) (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (x : Space) :
    gradSq (v t) x ≤
      3 * ‖fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)‖ ^ 2 := by
  unfold gradSq
  calc ∑ i : Fin 3, ‖dx (v t) i x‖ ^ 2
      ≤ ∑ _i : Fin 3, ‖fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hv.dx_eq_fderivWithin hI ht i x]
        have hle := (fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)).le_opNorm
          ((0 : ℝ), direction i)
        have hdir : ‖((0 : ℝ), direction i)‖ = 1 := by
          simp [Prod.norm_def, norm_direction_split]
        rw [hdir, mul_one] at hle
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 3 * ‖fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)‖ ^ 2 := by
        simp [Finset.sum_const]

theorem SmoothFiniteEnergy.integrable_gradSq_slice {v : Velocity} {I : Set ℝ}
    (hv : SmoothFiniteEnergy v I) (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun x : Space => gradSq (v t) x) volume := by
  rcases hv.2 {t} isCompact_singleton (singleton_subset_iff.mpr ht) 1 with ⟨B₁, hB₁⟩
  have hB₁t := hB₁ t (mem_singleton t)
  have hIU : UniqueDiffOn ℝ (I ×ˢ (univ : Set Space)) := hI.prod uniqueDiffOn_univ
  have hDF_cont : Continuous (fun x : Space =>
      fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)) := by
    have hc := hv.1.continuousOn_fderivWithin hIU (by simp)
    exact hc.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, trivial⟩
  have hmeas_1 : AEStronglyMeasurable
      (fun x : Space => iteratedFDerivWithin ℝ 1 (Function.uncurry v) (I ×ˢ univ) (t, x))
      volume :=
    aestronglyMeasurable_of_eLpNorm_lt_top (hB₁t.trans_lt ENNReal.coe_lt_top)
  have hDF_L2 : MemLp (fun x : Space =>
      fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    have heq : eLpNorm (fun x : Space =>
        fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)) 2 volume =
        eLpNorm (fun x : Space =>
          iteratedFDerivWithin ℝ 1 (Function.uncurry v) (I ×ˢ univ) (t, x)) 2 volume := by
      refine eLpNorm_congr_norm_ae hDF_cont.aestronglyMeasurable hmeas_1
        (Eventually.of_forall fun x => ?_)
      exact (norm_iteratedFDerivWithin_one _ (hIU (t, x) ⟨ht, trivial⟩)).symm
    rw [heq]
    exact hB₁t.trans_lt ENNReal.coe_lt_top
  have hdom : Integrable (fun x : Space =>
      3 * ‖fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hDF_L2.aestronglyMeasurable).mp hDF_L2).const_mul 3
  have hi_cont : ∀ i : Fin 3, Continuous (fun x : Space => ‖dx (v t) i x‖ ^ 2) := by
    intro i
    have hcomp : Continuous
        (((ContinuousLinearMap.apply ℝ Space ((0 : ℝ), direction i)) :
          (ℝ × Space →L[ℝ] Space) → Space) ∘
          fun x : Space => fderivWithin ℝ (Function.uncurry v) (I ×ˢ univ) (t, x)) :=
      (ContinuousLinearMap.apply ℝ Space ((0 : ℝ), direction i)).continuous.comp hDF_cont
    have hi : Continuous (fun x : Space => dx (v t) i x) :=
      hcomp.congr fun x => (hv.dx_eq_fderivWithin hI ht i x).symm
    exact hi.norm.pow 2
  have hgrad_cont : Continuous (fun x : Space => gradSq (v t) x) := by
    have heq : (fun x : Space => gradSq (v t) x) =
        fun x => ‖dx (v t) 0 x‖ ^ 2 + (‖dx (v t) 1 x‖ ^ 2 + ‖dx (v t) 2 x‖ ^ 2) := by
      ext x; simp [gradSq, Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact (hi_cont 0).add ((hi_cont 1).add (hi_cont 2))
  refine hdom.mono' hgrad_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gradSq_nonneg_split (v t) x)]
  exact hv.gradSq_le_three_mul_fderivWithin hI ht x

/-- Uniform `L²`-Lipschitz continuity in time on compact intervals `[a, b] ⊆ I` for
`SmoothFiniteEnergy` fields. -/
theorem SmoothFiniteEnergy.lipschitz_eLpNorm_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℝ → Space → E} {I : Set ℝ} (hv : SmoothFiniteEnergy v I) (hI : UniqueDiffOn ℝ I)
    {a b : ℝ} (_hab_lt : a < b) (hab : Icc a b ⊆ I) :
    ∃ B₁ : ℝ≥0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      eLpNorm (v t - v s) 2 volume ≤ ENNReal.ofReal |t - s| * B₁ := by
  rcases hv.2 (Icc a b) isCompact_Icc hab 1 with ⟨B₁, hB₁⟩
  let F := Function.uncurry v
  let DF := fderivWithin ℝ F (I ×ˢ (univ : Set Space))
  have hIU : UniqueDiffOn ℝ (I ×ˢ (univ : Set Space)) := hI.prod uniqueDiffOn_univ
  have hDF_cont : ContinuousOn DF (I ×ˢ univ) :=
    hv.1.continuousOn_fderivWithin hIU (by simp)
  have hDF_bound : ∀ τ ∈ Icc a b, ∫⁻ x : Space, ‖DF (τ, x)‖ₑ ^ (2 : ℝ) ≤ (B₁ : ℝ≥0∞) ^ (2 : ℝ) := by
    intro τ hτ
    have hB₁τ := hB₁ τ hτ
    have hDF_slice_cont : Continuous (fun x : Space => DF (τ, x)) :=
      hDF_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ => ⟨hab hτ, trivial⟩
    have hmeas_1 : AEStronglyMeasurable
        (fun x : Space => iteratedFDerivWithin ℝ 1 F (I ×ˢ univ) (τ, x)) volume :=
      aestronglyMeasurable_of_eLpNorm_lt_top (hB₁τ.trans_lt ENNReal.coe_lt_top)
    have heq : eLpNorm (fun x : Space => DF (τ, x)) 2 volume =
        eLpNorm (fun x : Space => iteratedFDerivWithin ℝ 1 F (I ×ˢ univ) (τ, x)) 2 volume := by
      refine eLpNorm_congr_norm_ae hDF_slice_cont.aestronglyMeasurable hmeas_1
        (Eventually.of_forall fun x => ?_)
      exact (norm_iteratedFDerivWithin_one F (hIU (τ, x) ⟨hab hτ, trivial⟩)).symm
    have hle : eLpNorm (fun x : Space => DF (τ, x)) 2 volume ≤ B₁ := by
      rw [heq]; exact hB₁τ
    have hrepr : eLpNorm (fun x : Space => DF (τ, x)) 2 volume =
        (∫⁻ x : Space, ‖DF (τ, x)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hDF_slice_cont.aestronglyMeasurable
    calc ∫⁻ x : Space, ‖DF (τ, x)‖ₑ ^ (2 : ℝ)
        = (eLpNorm (fun x : Space => DF (τ, x)) 2 volume) ^ (2 : ℝ) := by
            rw [hrepr, ← ENNReal.rpow_mul]; norm_num
      _ ≤ (B₁ : ℝ≥0∞) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle zero_le_two
  have aux : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
      eLpNorm (v t - v s) 2 volume ≤ ENNReal.ofReal (t - s) * B₁ := by
    intro s hs t ht hst
    have hst_sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hpoint : ∀ x : Space,
        ‖v t x - v s x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (t - s) * ∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ ^ (2 : ℝ) := by
      intro x
      let g : ℝ → E := fun τ => v τ x
      let g' : ℝ → E := fun τ => DF (τ, x) ((1 : ℝ), (0 : Space))
      have hg_cont : ContinuousOn g (uIcc s t) := by
        rw [uIcc_of_le hst.le]
        exact hv.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun τ hτ => ⟨hab (hst_sub hτ), trivial⟩
      have hDFx_cont : ContinuousOn (fun τ => DF (τ, x)) (Icc s t) :=
        hDF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun τ hτ => ⟨hab (hst_sub hτ), trivial⟩
      have hg'_cont : ContinuousOn g' (Icc s t) :=
        (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Space))).continuous.comp_continuousOn
          hDFx_cont
      have hg'_int : IntervalIntegrable g' volume s t :=
        hg'_cont.intervalIntegrable_of_Icc hst.le
      have hg_deriv : ∀ τ ∈ Ioo (min s t) (max s t), HasDerivWithinAt g (g' τ) (Ioi τ) τ := by
        rw [min_eq_left hst.le, max_eq_right hst.le]
        intro τ hτ
        have hnhds : I ×ˢ (univ : Set Space) ∈ 𝓝 (τ, x) := by
          refine Filter.mem_of_superset (prod_mem_nhds (Ioo_mem_nhds hτ.1 hτ.2) univ_mem) ?_
          intro z hz
          exact ⟨hab (hst_sub ⟨hz.1.1.le, hz.1.2.le⟩), trivial⟩
        have hdiff : DifferentiableAt ℝ F (τ, x) :=
          (hv.1.differentiableOn (by simp)).differentiableAt hnhds
        have hDF_eq : DF (τ, x) = fderiv ℝ F (τ, x) := fderivWithin_of_mem_nhds hnhds
        have hcomp : HasDerivAt (F ∘ fun r : ℝ => (r, x))
            (fderiv ℝ F (τ, x) ((1 : ℝ), (0 : Space))) τ :=
          hdiff.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ x))
        have hg_eq : (F ∘ fun r : ℝ => (r, x)) = g := rfl
        rw [hg_eq, ← hDF_eq] at hcomp
        exact hcomp.hasDerivWithinAt
      have hftc : ∫ τ in s..t, g' τ = v t x - v s x :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right hg_cont hg_deriv hg'_int
      have hnorm_le : ‖v t x - v s x‖ ≤ ∫ τ in Ioc s t, ‖DF (τ, x)‖ := by
        rw [← hftc]
        calc ‖∫ τ in s..t, g' τ‖
            ≤ ∫ τ in s..t, ‖g' τ‖ := intervalIntegral.norm_integral_le_integral_norm hst.le
          _ = ∫ τ in Ioc s t, ‖g' τ‖ := intervalIntegral.integral_of_le hst.le
          _ ≤ ∫ τ in Ioc s t, ‖DF (τ, x)‖ := by
              refine setIntegral_mono_on
                (hg'_cont.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (hDFx_cont.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                measurableSet_Ioc fun τ _ => ?_
              have hle := (DF (τ, x)).le_opNorm ((1 : ℝ), (0 : Space))
              have h10 : ‖((1 : ℝ), (0 : Space))‖ = 1 := by simp [Prod.norm_def]
              simpa [g', h10] using hle
      have hen : ‖v t x - v s x‖ₑ ≤ ∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ := by
        rw [← ofReal_norm]
        calc ENNReal.ofReal ‖v t x - v s x‖
            ≤ ENNReal.ofReal (∫ τ in Ioc s t, ‖DF (τ, x)‖) := ENNReal.ofReal_le_ofReal hnorm_le
          _ = ∫⁻ τ in Ioc s t, ENNReal.ofReal ‖DF (τ, x)‖ :=
              ofReal_integral_eq_lintegral_ofReal
                (hDFx_cont.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (Eventually.of_forall fun _ => norm_nonneg _)
          _ = ∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ := by simp
      have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
      have hmDF : AEMeasurable (fun τ => ‖DF (τ, x)‖ₑ) (volume.restrict (Ioc s t)) :=
        ((hDFx_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc).eNorm
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc s t)) hpq
        aemeasurable_const hmDF (f := fun _ => (1 : ℝ≥0∞)) (g := fun τ => ‖DF (τ, x)‖ₑ)
      have hcs' : (∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ) ≤
          (volume (Ioc s t)) ^ (1 / 2 : ℝ) *
            (∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        simpa [Pi.mul_apply] using hcs
      calc ‖v t x - v s x‖ₑ ^ (2 : ℝ)
          ≤ ((volume (Ioc s t)) ^ (1 / 2 : ℝ) *
              (∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow (hen.trans hcs') zero_le_two
        _ = ENNReal.ofReal (t - s) * ∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num [Real.volume_Ioc]
    have hmeas_restrict : AEMeasurable (fun p : ℝ × Space => ‖DF p‖ₑ ^ (2 : ℝ))
        (volume.restrict (Ioc s t ×ˢ univ)) := by
      have hc : ContinuousOn DF (Ioc s t ×ˢ univ) :=
        hDF_cont.mono (prod_mono (Ioc_subset_Icc_self.trans (hst_sub.trans hab)) Subset.rfl)
      exact ((hc.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)).eNorm).pow_const
        (2 : ℝ)
    have hint_le : ∫⁻ x : Space, ‖v t x - v s x‖ₑ ^ (2 : ℝ) ≤
        (ENNReal.ofReal (t - s) * B₁) ^ (2 : ℝ) := by
      have hmeas_x : AEMeasurable (fun x : Space => ∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ ^ (2 : ℝ))
          volume := by
        have hp : AEMeasurable (fun p : ℝ × Space => ‖DF p‖ₑ ^ (2 : ℝ))
            ((volume.restrict (Ioc s t)).prod volume) := by
          rw [Measure.volume_eq_prod ℝ Space, ← Measure.prod_restrict,
            Measure.restrict_univ] at hmeas_restrict
          exact hmeas_restrict
        exact hp.lintegral_prod_left'
      calc ∫⁻ x : Space, ‖v t x - v s x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x : Space, ENNReal.ofReal (t - s) * ∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ ^ (2 : ℝ) :=
            lintegral_mono hpoint
        _ = ENNReal.ofReal (t - s) * ∫⁻ x : Space, ∫⁻ τ in Ioc s t, ‖DF (τ, x)‖ₑ ^ (2 : ℝ) :=
            lintegral_const_mul'' _ hmeas_x
        _ = ENNReal.ofReal (t - s) * ∫⁻ τ in Ioc s t, ∫⁻ x : Space, ‖DF (τ, x)‖ₑ ^ (2 : ℝ) := by
            rw [← setLIntegral_prod_univ_symm hmeas_restrict,
              setLIntegral_prod_univ hmeas_restrict]
        _ ≤ ENNReal.ofReal (t - s) * ∫⁻ _τ in Ioc s t, (B₁ : ℝ≥0∞) ^ (2 : ℝ) := by
            apply mul_le_mul_right
            exact setLIntegral_mono' measurableSet_Ioc fun τ hτ =>
              hDF_bound τ (hst_sub (Ioc_subset_Icc_self hτ))
        _ = (ENNReal.ofReal (t - s) * B₁) ^ (2 : ℝ) := by
            rw [setLIntegral_const, Real.volume_Ioc,
              ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
              ENNReal.rpow_two, ENNReal.rpow_two]
            ring
    have hdiff_meas : AEStronglyMeasurable (v t - v s) volume :=
      ((hv.contDiff_slice (hab ht)).continuous.sub
        (hv.contDiff_slice (hab hs)).continuous).aestronglyMeasurable
    have hrepr : eLpNorm (v t - v s) 2 volume =
        (∫⁻ x : Space, ‖v t x - v s x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hdiff_meas
    rw [hrepr]
    calc (∫⁻ x : Space, ‖v t x - v s x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ((ENNReal.ofReal (t - s) * B₁) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = ENNReal.ofReal (t - s) * B₁ := by
          rw [← ENNReal.rpow_mul]; norm_num
  refine ⟨B₁, fun s hs t ht => ?_⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_of_pos (sub_pos.mpr hst)]
    exact aux s hs t ht hst
  · simp
  · have hneg : v t - v s = -(v s - v t) := by abel
    rw [hneg, eLpNorm_neg, abs_sub_comm, abs_of_pos (sub_pos.mpr hts)]
    exact aux t ht s hs hts

/-- Strong `L²` right-continuity at time `-1` for any `ClassicalFlow` whose domain `J`
contains `[-1, -1/2]` (covering both `Icc (-1) 0` and `Ico (-1) 0`). -/
theorem ClassicalFlow.tendsto_eLpNorm_initial {u : Velocity} {p : Pressure} {J : Set ℝ}
    (hu : ClassicalFlow u p J) (hJ : UniqueDiffOn ℝ J) (hsub : Icc (-1 : ℝ) (-1 / 2) ⊆ J) :
    Tendsto (fun s => eLpNorm (u s - u (-1)) 2 volume) (𝓝[>] (-1)) (𝓝 0) := by
  rcases hu.smoothFiniteEnergy_u.lipschitz_eLpNorm_two hJ (by norm_num) hsub with ⟨B₁, hB₁⟩
  have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal |s - (-1)| * (B₁ : ℝ≥0∞)) (𝓝[>] (-1)) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => ENNReal.ofReal (|s - (-1)| * (B₁ : ℝ))) :=
      ENNReal.continuous_ofReal.comp (((continuous_id.sub continuous_const).abs).mul continuous_const)
    have hEq : (fun s : ℝ => ENNReal.ofReal (|s - (-1)| * (B₁ : ℝ))) =
        fun s : ℝ => ENNReal.ofReal |s - (-1)| * (B₁ : ℝ≥0∞) := by
      ext s
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [← hEq]
    simpa using (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => bot_le) ?_
  have hmem : Ioo (-1 : ℝ) (-1 / 2) ∈ 𝓝[>] (-1 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio (-1 / 2 : ℝ), Iio_mem_nhds (by norm_num), fun s hs => ⟨hs.2, hs.1⟩⟩
  filter_upwards [hmem] with s hs
  exact hB₁ (-1) ⟨le_rfl, by norm_num⟩ s ⟨hs.1.le, hs.2.le⟩

/-- Continuity of `t ↦ energy (w t) univ` on compact intervals `[t₁, t₂]` (`t₁ < t₂`)
for any `SmoothFiniteEnergy` velocity field. -/
theorem SmoothFiniteEnergy.continuousOn_energy_Icc {w : Velocity} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ < t₂) (hw : SmoothFiniteEnergy w (Icc t₁ t₂)) :
    ContinuousOn (fun t => energy (w t) univ) (Icc t₁ t₂) := by
  rcases hw.lipschitz_eLpNorm_two (uniqueDiffOn_Icc ht₁₂) ht₁₂ Subset.rfl with ⟨B₁, hB₁⟩
  intro t₀ ht₀
  rw [ContinuousWithinAt]
  refine tendsto_energy_of_tendsto_eLpNorm_sub (hw.memLp_slice ht₀) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact hw.memLp_slice hs
  · have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal |s - t₀| * (B₁ : ℝ≥0∞))
        (𝓝[Icc t₁ t₂] t₀) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => ENNReal.ofReal (|s - t₀| * (B₁ : ℝ))) :=
        ENNReal.continuous_ofReal.comp
          (((continuous_id.sub continuous_const).abs).mul continuous_const)
      have hEq : (fun s : ℝ => ENNReal.ofReal (|s - t₀| * (B₁ : ℝ))) =
          fun s : ℝ => ENNReal.ofReal |s - t₀| * (B₁ : ℝ≥0∞) := by
        ext s
        rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_coe_nnreal]
      rw [← hEq]
      simpa using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hB₁ t₀ ht₀ s hs

/-! ### Pointwise Euclidean and convective difference algebra -/

theorem space_eq_sum_direction (y : Space) : y = ∑ i : Fin 3, (y i) • direction i := by
  ext j
  simp [direction, Pi.single_apply]

theorem fderiv_apply_eq_sum_dx (g : Space → Space) (x y : Space) :
    fderiv ℝ g x y = ∑ i : Fin 3, (y i) • dx g i x := by
  calc fderiv ℝ g x y
      = fderiv ℝ g x (∑ i : Fin 3, (y i) • direction i) := by rw [← space_eq_sum_direction y]
    _ = ∑ i : Fin 3, (y i) • dx g i x := by simp [dx, map_sum, map_smul]

/-- Pointwise Cauchy–Schwarz and Young bound on the convective trilinear integrand
`⟨(g · ∇) g, v_x⟩ ≤ (1/2) |∇g|² + (1/2) ‖v_x‖² ‖g‖²`. -/
theorem convective_inner_le_half_gradSq (g : Space → Space) (x v_x : Space) :
    inner ℝ (fderiv ℝ g x (g x)) v_x ≤
      (1 / 2 : ℝ) * gradSq g x + (1 / 2 : ℝ) * ‖v_x‖ ^ 2 * ‖g x‖ ^ 2 := by
  have hexp : inner ℝ (fderiv ℝ g x (g x)) v_x =
      ∑ i : Fin 3, (g x i) * inner ℝ (dx g i x) v_x := by
    rw [fderiv_apply_eq_sum_dx, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [real_inner_smul_left]
  rw [hexp, gradSq, EuclideanSpace.real_norm_sq_eq (g x), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcs : |inner ℝ (dx g i x) v_x| ≤ ‖dx g i x‖ * ‖v_x‖ := abs_real_inner_le_norm _ _
  have hprod : (g x i) * inner ℝ (dx g i x) v_x ≤ |g x i| * (‖dx g i x‖ * ‖v_x‖) := by
    calc (g x i) * inner ℝ (dx g i x) v_x
        ≤ |(g x i) * inner ℝ (dx g i x) v_x| := le_abs_self _
      _ = |g x i| * |inner ℝ (dx g i x) v_x| := abs_mul _ _
      _ ≤ |g x i| * (‖dx g i x‖ * ‖v_x‖) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
  have hsq : 0 ≤ (‖dx g i x‖ - |g x i| * ‖v_x‖) ^ 2 := sq_nonneg _
  have habs : |g x i| ^ 2 = (g x i) ^ 2 := sq_abs (g x i)
  nlinarith

theorem dx_sub_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space) :
    dx (f - g) i x = dx f i x - dx g i x := by
  rw [dx, dx, dx, fderiv_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x)]
  rfl

theorem divV_sub_apply {f g : Space → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Space) : divV (f - g) x = divV f x - divV g x := by
  unfold divV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_sub_apply hf hg i x, PiLp.sub_apply]

theorem grad_sub_apply {p q : Space → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (x : Space) : grad (p - q) x = grad p x - grad q x := by
  ext i
  simp [grad, dx_sub_apply hp hq i x]

theorem lap_sub_apply {f g : Space → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Space) : lap (f - g) x = lap f x - lap g x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdf : ContDiff ℝ ∞ (dx f i) :=
    ((ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.comp
      (hf.fderiv_right (by simp)))
  have hdg : ContDiff ℝ ∞ (dx g i) :=
    ((ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.comp
      (hg.fderiv_right (by simp)))
  have heq : dx (f - g) i = dx f i - dx g i := funext (dx_sub_apply hf hg i)
  rw [heq, dx_sub_apply hdf hdg i x]

theorem convective_sub_decomp {u_s v_s : Space → Space}
    (hu : ContDiff ℝ ∞ u_s) (hv : ContDiff ℝ ∞ v_s) (x : Space) :
    fderiv ℝ u_s x (u_s x) - fderiv ℝ v_s x (v_s x) =
      fderiv ℝ (u_s - v_s) x (u_s x) + fderiv ℝ v_s x ((u_s - v_s) x) := by
  have hdu := hu.differentiable (by simp) x
  have hdv := hv.differentiable (by simp) x
  rw [fderiv_sub hdu hdv]
  change _ = (fderiv ℝ u_s x (u_s x) - fderiv ℝ v_s x (u_s x)) +
    fderiv ℝ v_s x (u_s x - v_s x)
  rw [map_sub]
  abel

/-! ## Difference energy identity, Grönwall away from `-1`, and initial/open-top limits -/

/-- Instantaneous spatial `L²` pairing identity at time `s ∈ Ioo t₁ t₂` for `w = u - v`. -/
theorem difference_energy_slice_identity
    (hTest : IncompressibleEnergyTesting)
    {u v : Velocity} {p q : Pressure} {I₁ I₂ : Set ℝ}
    (hu : ClassicalFlow u p I₁) (hv : ClassicalFlow v q I₂)
    (hI₁ : UniqueDiffOn ℝ I₁) (hI₂ : UniqueDiffOn ℝ I₂)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hsub₁ : Icc t₁ t₂ ⊆ I₁) (hsub₂ : Icc t₁ t₂ ⊆ I₂)
    {s : ℝ} (hs : s ∈ Ioo t₁ t₂) :
    let w := u - v
    Integrable (fun x : Space => inner ℝ (fderiv ℝ (w s) x (w s x)) (v s x)) volume ∧
    ∫ x : Space, inner ℝ (deriv (fun τ => w τ x) s) (w s x) =
      (- ∫ x : Space, gradSq (w s) x) +
        ∫ x : Space, inner ℝ (fderiv ℝ (w s) x (w s x)) (v s x) := by
  intro w
  have hu_sfe : SmoothFiniteEnergy u (Icc t₁ t₂) :=
    hu.smoothFiniteEnergy_u.mono_Icc hI₁ ht₁₂ hsub₁
  have hv_sfe : SmoothFiniteEnergy v (Icc t₁ t₂) :=
    hv.smoothFiniteEnergy_u.mono_Icc hI₂ ht₁₂ hsub₂
  have hp_sfe : SmoothFiniteEnergy p (Icc t₁ t₂) :=
    hu.smoothFiniteEnergy_p.mono_Icc hI₁ ht₁₂ hsub₁
  have hq_sfe : SmoothFiniteEnergy q (Icc t₁ t₂) :=
    hv.smoothFiniteEnergy_p.mono_Icc hI₂ ht₁₂ hsub₂
  have hw_sfe : SmoothFiniteEnergy w (Icc t₁ t₂) :=
    hu_sfe.sub hv_sfe (uniqueDiffOn_Icc ht₁₂)
  have hπ_sfe : SmoothFiniteEnergy (p - q) (Icc t₁ t₂) :=
    hp_sfe.sub hq_sfe (uniqueDiffOn_Icc ht₁₂)
  rcases hTest with ⟨_, hLap, hGrad, hConv⟩
  have hs_Icc : s ∈ Icc t₁ t₂ := ⟨hs.1.le, hs.2.le⟩
  have hs_int₁ : s ∈ interior I₁ :=
    interior_mono hsub₁ (by simpa [interior_Icc] using hs)
  have hs_int₂ : s ∈ interior I₂ :=
    interior_mono hsub₂ (by simpa [interior_Icc] using hs)
  have hu_cd : ContDiff ℝ ∞ (u s) := hu_sfe.contDiff_slice hs_Icc
  have hv_cd : ContDiff ℝ ∞ (v s) := hv_sfe.contDiff_slice hs_Icc
  have hp_cd : ContDiff ℝ ∞ (p s) := hp_sfe.contDiff_slice hs_Icc
  have hq_cd : ContDiff ℝ ∞ (q s) := hq_sfe.contDiff_slice hs_Icc
  have hdiv_u : ∀ x : Space, divV (u s) x = 0 := fun x => hu.solenoidal s (hsub₁ hs_Icc) x trivial
  have hdiv_v : ∀ x : Space, divV (v s) x = 0 := fun x => hv.solenoidal s (hsub₂ hs_Icc) x trivial
  have hdiv_w : ∀ x : Space, divV (w s) x = 0 := by
    intro x
    change divV (u s - v s) x = 0
    rw [divV_sub_apply hu_cd hv_cd x, hdiv_u x, hdiv_v x, sub_self]
  have hpde : ∀ x : Space,
      inner ℝ (deriv (fun τ => w τ x) s) (w s x) =
        inner ℝ (lap (w s) x) (w s x) -
        inner ℝ (grad ((p - q) s) x) (w s x) -
        inner ℝ (fderiv ℝ (w s) x (u s x)) (w s x) -
        inner ℝ (fderiv ℝ (v s) x (w s x)) (w s x) := by
    intro x
    have hnhds : Icc t₁ t₂ ×ˢ (univ : Set Space) ∈ 𝓝 (s, x) := by
      refine Filter.mem_of_superset (prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) univ_mem) ?_
      intro z hz
      exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, trivial⟩
    have hdu_t : DifferentiableAt ℝ (fun τ => u τ x) s := by
      have hd : DifferentiableAt ℝ (Function.uncurry u) (s, x) :=
        (hu_sfe.1.differentiableOn (by simp)).differentiableAt hnhds
      have hc : HasDerivAt (Function.uncurry u ∘ fun τ : ℝ => (τ, x))
          (fderiv ℝ (Function.uncurry u) (s, x) ((1 : ℝ), (0 : Space))) s :=
        hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
      exact hc.differentiableAt
    have hdv_t : DifferentiableAt ℝ (fun τ => v τ x) s := by
      have hd : DifferentiableAt ℝ (Function.uncurry v) (s, x) :=
        (hv_sfe.1.differentiableOn (by simp)).differentiableAt hnhds
      have hc : HasDerivAt (Function.uncurry v ∘ fun τ : ℝ => (τ, x))
          (fderiv ℝ (Function.uncurry v) (s, x) ((1 : ℝ), (0 : Space))) s :=
        hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
      exact hc.differentiableAt
    have hmom_u := hu.momentum s hs_int₁ x trivial
    have hmom_v := hv.momentum s hs_int₂ x trivial
    have hdt : deriv (fun τ => w τ x) s =
        (lap (u s) x - lap (v s) x) - (grad (p s) x - grad (q s) x) -
        (fderiv ℝ (u s) x (u s x) - fderiv ℝ (v s) x (v s x)) := by
      have hsub_d : deriv (fun τ => u τ x - v τ x) s =
          deriv (fun τ => u τ x) s - deriv (fun τ => v τ x) s :=
        (hdu_t.hasDerivAt.sub hdv_t.hasDerivAt).deriv
      change deriv (fun τ => u τ x - v τ x) s = _
      rw [hsub_d, eq_sub_of_add_eq hmom_u, eq_sub_of_add_eq hmom_v]
      abel
    have hlap : lap (w s) x = lap (u s) x - lap (v s) x := lap_sub_apply hu_cd hv_cd x
    have hgr : grad ((p - q) s) x = grad (p s) x - grad (q s) x := grad_sub_apply hp_cd hq_cd x
    have hcv : fderiv ℝ (u s) x (u s x) - fderiv ℝ (v s) x (v s x) =
        fderiv ℝ (w s) x (u s x) + fderiv ℝ (v s) x (w s x) := convective_sub_decomp hu_cd hv_cd x
    rw [hdt, ← hlap, ← hgr, hcv]
    simp only [inner_sub_left, inner_add_left]
    ring
  have hILap := hLap t₁ t₂ w ht₁₂ hw_sfe s hs
  have hIGrad := hGrad t₁ t₂ w (p - q) ht₁₂ hw_sfe hπ_sfe s hs hdiv_w
  have hIConv1 := hConv t₁ t₂ u w w ht₁₂ hu_sfe hw_sfe hw_sfe s hs hdiv_u
  have hIConv2 := hConv t₁ t₂ w v w ht₁₂ hw_sfe hv_sfe hw_sfe s hs hdiv_w
  have hIConv_wv := (hConv t₁ t₂ w w v ht₁₂ hw_sfe hw_sfe hv_sfe s hs hdiv_w).1
  have hzero1 : ∫ x : Space, inner ℝ (fderiv ℝ (w s) x (u s x)) (w s x) = 0 := by
    linarith [hIConv1.2]
  refine ⟨hIConv_wv, ?_⟩
  simp_rw [hpde]
  have hs1 := integral_sub ((hILap.1.sub hIGrad.1).sub hIConv1.1) hIConv2.1
  have hs2 := integral_sub (hILap.1.sub hIGrad.1) hIConv1.1
  have hs3 := integral_sub hILap.1 hIGrad.1
  dsimp only [Pi.sub_apply] at hs1 hs2 hs3
  dsimp only [Pi.sub_apply] at hIGrad ⊢
  rw [hs1, hs2, hs3, hILap.2, hIGrad.2, hzero1, hIConv2.2]
  ring

/-- Exact integrated energy identity on `[t₁, t₂]` for the difference `w = u - v` of two
`ClassicalFlow`s, derived from `IncompressibleEnergyTesting`. -/
theorem difference_energy_identity
    (hTest : IncompressibleEnergyTesting)
    {u v : Velocity} {p q : Pressure} {I₁ I₂ : Set ℝ}
    (hu : ClassicalFlow u p I₁) (hv : ClassicalFlow v q I₂)
    (hI₁ : UniqueDiffOn ℝ I₁) (hI₂ : UniqueDiffOn ℝ I₂)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hsub₁ : Icc t₁ t₂ ⊆ I₁) (hsub₂ : Icc t₁ t₂ ⊆ I₂) :
    let w := u - v
    (1 / 2 : ℝ) * energy (w t₂) univ - (1 / 2 : ℝ) * energy (w t₁) univ =
      ∫ s in Ioo t₁ t₂,
        ((- ∫ x : Space, gradSq (w s) x) +
          ∫ x : Space, inner ℝ (fderiv ℝ (w s) x (w s x)) (v s x)) := by
  intro w
  have hw_sfe : SmoothFiniteEnergy w (Icc t₁ t₂) :=
    (hu.smoothFiniteEnergy_u.mono_Icc hI₁ ht₁₂ hsub₁).sub
      (hv.smoothFiniteEnergy_u.mono_Icc hI₂ ht₁₂ hsub₂) (uniqueDiffOn_Icc ht₁₂)
  rw [(hTest.1 t₁ t₂ w ht₁₂ hw_sfe).2]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
    (difference_energy_slice_identity hTest hu hv hI₁ hI₂ ht₁₂ hsub₁ hsub₂ hs).2

/-- Joint integrability of `gradSq` on `Ioo t₁ t₂ ×ˢ univ` for any `SmoothFiniteEnergy` velocity
on `[t₁, t₂]`. -/
theorem SmoothFiniteEnergy.integrableOn_gradSq_Ioo {w : Velocity} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ < t₂) (hw : SmoothFiniteEnergy w (Icc t₁ t₂)) :
    IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo t₁ t₂ ×ˢ univ) volume := by
  rcases hw.2 (Icc t₁ t₂) isCompact_Icc Subset.rfl 1 with ⟨B₁, hB₁⟩
  have hUIcc : UniqueDiffOn ℝ (Icc t₁ t₂ ×ˢ (univ : Set Space)) :=
    (uniqueDiffOn_Icc ht₁₂).prod uniqueDiffOn_univ
  have hDF_cont : ContinuousOn
      (fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ)) (Icc t₁ t₂ ×ˢ univ) :=
    hw.1.continuousOn_fderivWithin hUIcc (by simp)
  have hi_cont : ∀ i : Fin 3,
      ContinuousOn (fun z : ℝ × Space => ‖dx (w z.1) i z.2‖ ^ 2) (Icc t₁ t₂ ×ˢ univ) := by
    intro i
    have hi : ContinuousOn (fun z : ℝ × Space =>
        fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) z ((0 : ℝ), direction i))
        (Icc t₁ t₂ ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ Space ((0 : ℝ), direction i)).continuous.comp_continuousOn
        hDF_cont
    have hi' : ContinuousOn (fun z : ℝ × Space => dx (w z.1) i z.2) (Icc t₁ t₂ ×ˢ univ) :=
      hi.congr fun z hz => hw.dx_eq_fderivWithin (uniqueDiffOn_Icc ht₁₂) hz.1 i z.2
    exact hi'.norm.pow 2
  have hgrad_cont : ContinuousOn (fun z : ℝ × Space => gradSq (w z.1) z.2)
      (Icc t₁ t₂ ×ˢ univ) := by
    have heq : (fun z : ℝ × Space => gradSq (w z.1) z.2) =
        fun z => ‖dx (w z.1) 0 z.2‖ ^ 2 + (‖dx (w z.1) 1 z.2‖ ^ 2 + ‖dx (w z.1) 2 z.2‖ ^ 2) := by
      ext z; simp [gradSq, Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact (hi_cont 0).add ((hi_cont 1).add (hi_cont 2))
  have hmeas : AEStronglyMeasurable (fun z : ℝ × Space => gradSq (w z.1) z.2)
      (volume.restrict (Ioo t₁ t₂ ×ˢ univ)) :=
    (hgrad_cont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).aestronglyMeasurable
      (measurableSet_Ioo.prod MeasurableSet.univ)
  refine ⟨hmeas, ?_⟩
  change ∫⁻ z in Ioo t₁ t₂ ×ˢ (univ : Set Space), ‖gradSq (w z.1) z.2‖ₑ < ⊤
  rw [setLIntegral_prod_univ hmeas.eNorm]
  calc ∫⁻ s in Ioo t₁ t₂, ∫⁻ x : Space, ‖gradSq (w s) x‖ₑ
      ≤ ∫⁻ _s in Ioo t₁ t₂, (3 : ℝ≥0∞) * (B₁ : ℝ≥0∞) ^ (2 : ℝ) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        have hs' : s ∈ Icc t₁ t₂ := ⟨hs.1.le, hs.2.le⟩
        have hB₁s := hB₁ s hs'
        have hDFs_cont : Continuous (fun x : Space =>
            fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)) :=
          hDF_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun _ => ⟨hs', trivial⟩
        have hmeas_1 : AEStronglyMeasurable
            (fun x : Space =>
              iteratedFDerivWithin ℝ 1 (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x))
            volume :=
          aestronglyMeasurable_of_eLpNorm_lt_top (hB₁s.trans_lt ENNReal.coe_lt_top)
        have heq : eLpNorm (fun x : Space =>
            fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)) 2 volume =
            eLpNorm (fun x : Space =>
              iteratedFDerivWithin ℝ 1 (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x))
              2 volume := by
          refine eLpNorm_congr_norm_ae hDFs_cont.aestronglyMeasurable hmeas_1
            (Eventually.of_forall fun x => ?_)
          exact (norm_iteratedFDerivWithin_one _ (hUIcc (s, x) ⟨hs', trivial⟩)).symm
        have hleB : eLpNorm (fun x : Space =>
            fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)) 2 volume ≤ B₁ := by
          rw [heq]; exact hB₁s
        have hrepr : eLpNorm (fun x : Space =>
            fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)) 2 volume =
            (∫⁻ x : Space,
              ‖fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)‖ₑ ^ (2 : ℝ)) ^
              (1 / 2 : ℝ) := by
          simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hDFs_cont.aestronglyMeasurable
        have hDFs_sq : ∫⁻ x : Space,
            ‖fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)‖ₑ ^ (2 : ℝ) ≤
            (B₁ : ℝ≥0∞) ^ (2 : ℝ) := by
          calc ∫⁻ x : Space,
                ‖fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)‖ₑ ^ (2 : ℝ)
              = (eLpNorm (fun x : Space =>
                  fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)) 2 volume) ^
                  (2 : ℝ) := by
                rw [hrepr, ← ENNReal.rpow_mul]; norm_num
            _ ≤ (B₁ : ℝ≥0∞) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hleB zero_le_two
        calc ∫⁻ x : Space, ‖gradSq (w s) x‖ₑ
            ≤ ∫⁻ x : Space, (3 : ℝ≥0∞) *
                ‖fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)‖ₑ ^ (2 : ℝ) := by
              refine lintegral_mono fun x => ?_
              rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (gradSq_nonneg_split (w s) x)]
              have hpt := hw.gradSq_le_three_mul_fderivWithin (uniqueDiffOn_Icc ht₁₂) hs' x
              calc ENNReal.ofReal (gradSq (w s) x)
                  ≤ ENNReal.ofReal (3 *
                      ‖fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)‖ ^ 2) :=
                    ENNReal.ofReal_le_ofReal hpt
                _ = (3 : ℝ≥0∞) *
                      ‖fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)‖ₑ ^
                        (2 : ℝ) := by
                    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
                      ← Real.rpow_two,
                      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
                    simp
          _ = (3 : ℝ≥0∞) * ∫⁻ x : Space,
                ‖fderivWithin ℝ (Function.uncurry w) (Icc t₁ t₂ ×ˢ univ) (s, x)‖ₑ ^ (2 : ℝ) :=
              lintegral_const_mul' _ _ (by simp)
          _ ≤ (3 : ℝ≥0∞) * (B₁ : ℝ≥0∞) ^ (2 : ℝ) := by gcongr
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Ioo]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg zero_le_two
            ENNReal.coe_ne_top))
          ENNReal.ofReal_lt_top

/-- Grönwall energy and gradient dissipation bound on `[t₁, t₂]` away from `-1`. -/
theorem difference_energy_gronwall_away
    (hTest : IncompressibleEnergyTesting)
    {u v : Velocity} {p q : Pressure} {I₁ I₂ : Set ℝ}
    (hu : ClassicalFlow u p I₁) (hv : ClassicalFlow v q I₂)
    (hI₁ : UniqueDiffOn ℝ I₁) (hI₂ : UniqueDiffOn ℝ I₂)
    {t₁ t₂ B_v : ℝ} (ht₁₂ : t₁ < t₂) (hsub₁ : Icc t₁ t₂ ⊆ I₁) (hsub₂ : Icc t₁ t₂ ⊆ I₂)
    (_hBv_nn : 0 ≤ B_v) (hBv : ∀ s ∈ Icc t₁ t₂, ∀ x : Space, ‖v s x‖ ≤ B_v) :
    let w := u - v
    ∀ t ∈ Icc t₁ t₂,
      IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo t₁ t ×ˢ univ) volume ∧
      energy (w t) univ + (∫ s in Ioo t₁ t, ∫ x : Space, gradSq (w s) x) ≤
        energy (w t₁) univ * Real.exp (B_v ^ 2 * (t - t₁)) := by
  intro w
  have hu_sfe : SmoothFiniteEnergy u (Icc t₁ t₂) :=
    hu.smoothFiniteEnergy_u.mono_Icc hI₁ ht₁₂ hsub₁
  have hv_sfe : SmoothFiniteEnergy v (Icc t₁ t₂) :=
    hv.smoothFiniteEnergy_u.mono_Icc hI₂ ht₁₂ hsub₂
  have hw_sfe : SmoothFiniteEnergy w (Icc t₁ t₂) :=
    hu_sfe.sub hv_sfe (uniqueDiffOn_Icc ht₁₂)
  have hE_cont : ContinuousOn (fun s => energy (w s) univ) (Icc t₁ t₂) :=
    hw_sfe.continuousOn_energy_Icc ht₁₂
  have hgrad_int_Ioo :
      IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo t₁ t₂ ×ˢ univ) volume :=
    hw_sfe.integrableOn_gradSq_Ioo ht₁₂
  have hineq : ∀ t ∈ Icc t₁ t₂,
      energy (w t) univ + (∫ s in Ioo t₁ t, ∫ x : Space, gradSq (w s) x) ≤
        energy (w t₁) univ + B_v ^ 2 * ∫ s in Ioo t₁ t, energy (w s) univ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · simp
    · have hw_t : SmoothFiniteEnergy w (Icc t₁ t) :=
        hw_sfe.mono_Icc (uniqueDiffOn_Icc ht₁₂) ht_gt (Icc_subset_Icc_right ht.2)
      have hT := hTest.1 t₁ t w ht_gt hw_t
      have hdt_int : IntegrableOn
          (fun s => ∫ x : Space, inner ℝ (deriv (fun τ => w τ x) s) (w s x))
          (Ioo t₁ t) volume :=
        (integrable_prod_of_integrableOn hT.1).integral_prod_left
      have hgrad_t : IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2)
          (Ioo t₁ t ×ˢ univ) volume :=
        hgrad_int_Ioo.mono_set (prod_mono (Ioo_subset_Ioo_right ht.2) Subset.rfl)
      have hgrad_s : IntegrableOn (fun s => ∫ x : Space, gradSq (w s) x) (Ioo t₁ t) volume :=
        (integrable_prod_of_integrableOn hgrad_t).integral_prod_left
      have hE_int : IntegrableOn (fun s => energy (w s) univ) (Ioo t₁ t) volume :=
        (hE_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hub :
          (∫ s in Ioo t₁ t, ∫ x : Space, inner ℝ (deriv (fun τ => w τ x) s) (w s x)) ≤
          ∫ s in Ioo t₁ t,
            (-(1 / 2 : ℝ) * (∫ x : Space, gradSq (w s) x) +
              (1 / 2 : ℝ) * B_v ^ 2 * energy (w s) univ) := by
        refine setIntegral_mono_on hdt_int
          ((hgrad_s.const_mul (-(1 / 2 : ℝ))).add (hE_int.const_mul ((1 / 2) * B_v ^ 2)))
          measurableSet_Ioo fun s hs => ?_
        have hs_t₂ : s ∈ Ioo t₁ t₂ := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hs_Icc : s ∈ Icc t₁ t₂ := ⟨hs_t₂.1.le, hs_t₂.2.le⟩
        have hslice := difference_energy_slice_identity hTest hu hv hI₁ hI₂ ht₁₂ hsub₁ hsub₂ hs_t₂
        have hIGs : Integrable (fun x : Space => gradSq (w s) x) volume :=
          hw_sfe.integrable_gradSq_slice (uniqueDiffOn_Icc ht₁₂) hs_Icc
        have hIWs : Integrable (fun x : Space => ‖w s x‖ ^ 2) volume :=
          hw_sfe.integrable_sq_slice hs_Icc
        have hconv_le : ∫ x : Space, inner ℝ (fderiv ℝ (w s) x (w s x)) (v s x) ≤
            (1 / 2 : ℝ) * (∫ x : Space, gradSq (w s) x) +
              (1 / 2 : ℝ) * B_v ^ 2 * energy (w s) univ := by
          calc ∫ x : Space, inner ℝ (fderiv ℝ (w s) x (w s x)) (v s x)
              ≤ ∫ x : Space, ((1 / 2 : ℝ) * gradSq (w s) x +
                  (1 / 2 : ℝ) * B_v ^ 2 * ‖w s x‖ ^ 2) := by
                refine integral_mono hslice.1
                  ((hIGs.const_mul (1 / 2)).add (hIWs.const_mul ((1 / 2) * B_v ^ 2)))
                  fun x => ?_
                have h1 := convective_inner_le_half_gradSq (w s) x (v s x)
                have hv_sq : ‖v s x‖ ^ 2 ≤ B_v ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hBv s hs_Icc x) 2
                nlinarith [sq_nonneg ‖w s x‖]
            _ = (1 / 2 : ℝ) * (∫ x : Space, gradSq (w s) x) +
                  (1 / 2 : ℝ) * B_v ^ 2 * energy (w s) univ := by
                rw [integral_add (hIGs.const_mul _) (hIWs.const_mul _),
                  integral_const_mul, integral_const_mul, energy, Measure.restrict_univ]
        linarith [hslice.2, hconv_le]
      have hsplit :
          (∫ s in Ioo t₁ t,
            (-(1 / 2 : ℝ) * (∫ x : Space, gradSq (w s) x) +
              (1 / 2 : ℝ) * B_v ^ 2 * energy (w s) univ)) =
          -(1 / 2 : ℝ) * (∫ s in Ioo t₁ t, ∫ x : Space, gradSq (w s) x) +
            (1 / 2 : ℝ) * B_v ^ 2 * (∫ s in Ioo t₁ t, energy (w s) univ) := by
        rw [integral_add (hgrad_s.const_mul _) (hE_int.const_mul _),
          integral_const_mul, integral_const_mul]
      linarith [hT.2, hub, hsplit]
  have hgron := genericGronwall t₁ t₂ (energy (w t₁) univ) (B_v ^ 2)
    (fun s => energy (w s) univ) ht₁₂.le (energy_univ_nonneg _) (sq_nonneg B_v) hE_cont
    (fun t ht => ⟨energy_univ_nonneg _, by
      have hgrad_nn : 0 ≤ ∫ s in Ioo t₁ t, ∫ x : Space, gradSq (w s) x :=
        setIntegral_nonneg measurableSet_Ioo fun s _ =>
          integral_nonneg fun x => gradSq_nonneg_split (w s) x
      linarith [hineq t ht]⟩)
  intro t ht
  exact ⟨hgrad_int_Ioo.mono_set (prod_mono (Ioo_subset_Ioo_right ht.2) Subset.rfl),
    (hineq t ht).trans (hgron t ht).1⟩

/-- Monotone convergence of restricted Lebesgue integrals over an increasing union of
measurable sets. -/
theorem setLIntegral_iUnion_of_monotone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : ℕ → Set α} (hS_meas : ∀ n, MeasurableSet (S n)) (hS_mono : Monotone S)
    (F : α → ℝ≥0∞) (hF : AEMeasurable F (μ.restrict (⋃ n, S n))) :
    (∫⁻ z in ⋃ n, S n, F z ∂μ) = ⨆ n, ∫⁻ z in S n, F z ∂μ := by
  let T := ⋃ n, S n
  have hT_meas : MeasurableSet T := MeasurableSet.iUnion hS_meas
  have hind_meas : ∀ n, AEMeasurable ((S n).indicator F) μ := by
    intro n
    have hFn : AEMeasurable F (μ.restrict (S n)) :=
      hF.mono_measure (Measure.restrict_mono (subset_iUnion S n) le_rfl)
    exact (aemeasurable_indicator_iff (hS_meas n)).mpr hFn
  have hind_mono : ∀ᵐ z ∂μ, Monotone (fun n => (S n).indicator F z) :=
    Eventually.of_forall fun z _ _ hij => Set.indicator_le_indicator_of_subset (hS_mono hij)
      (fun _ => bot_le) z
  have hind_iSup : ∀ z, (⨆ n, (S n).indicator F z) = T.indicator F z := by
    intro z
    by_cases hz : z ∈ T
    · rcases mem_iUnion.mp hz with ⟨N, hN⟩
      rw [indicator_of_mem hz]
      refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le N (by simp [indicator_of_mem hN]))
      by_cases hzn : z ∈ S n <;> simp [hzn]
    · have hzn : ∀ n, z ∉ S n := fun n h => hz (mem_iUnion.mpr ⟨n, h⟩)
      simp [hz, hzn]
  calc ∫⁻ z in T, F z ∂μ
      = ∫⁻ z, T.indicator F z ∂μ := (lintegral_indicator hT_meas _).symm
    _ = ∫⁻ z, ⨆ n, (S n).indicator F z ∂μ := by simp_rw [hind_iSup]
    _ = ⨆ n, ∫⁻ z, (S n).indicator F z ∂μ := lintegral_iSup' hind_meas hind_mono
    _ = ⨆ n, ∫⁻ z in S n, F z ∂μ := by
        congr 1; ext n; exact lintegral_indicator (hS_meas n) _

/-- Continuity of `(t, x) ↦ gradSq (w t) x` on the open slab `Ioo (-1) 0 ×ˢ univ` for any
smooth velocity `w` on `Ioo (-1) 0`. -/
theorem continuousOn_gradSq_Ioo {w : Velocity} (hw : smooth w univ (Ioo (-1) 0)) :
    ContinuousOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo (-1) 0 ×ˢ univ) := by
  have hUopen : UniqueDiffOn ℝ (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set Space)) :=
    isOpen_Ioo.uniqueDiffOn.prod uniqueDiffOn_univ
  have hDF_open : ContinuousOn
      (fderivWithin ℝ (Function.uncurry w) (Ioo (-1) 0 ×ˢ univ)) (Ioo (-1) 0 ×ˢ univ) :=
    hw.continuousOn_fderivWithin hUopen (by simp)
  have hi_cont : ∀ i : Fin 3,
      ContinuousOn (fun z : ℝ × Space => ‖dx (w z.1) i z.2‖ ^ 2) (Ioo (-1) 0 ×ˢ univ) := by
    intro i
    have hi : ContinuousOn (fun z : ℝ × Space =>
        fderivWithin ℝ (Function.uncurry w) (Ioo (-1) 0 ×ˢ univ) z ((0 : ℝ), direction i))
        (Ioo (-1) 0 ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ Space ((0 : ℝ), direction i)).continuous.comp_continuousOn
        hDF_open
    have hi' : ContinuousOn (fun z : ℝ × Space => dx (w z.1) i z.2) (Ioo (-1) 0 ×ˢ univ) := by
      refine hi.congr fun z hz => ?_
      have hnhds : Ioo (-1 : ℝ) 0 ×ˢ (univ : Set Space) ∈ 𝓝 z :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds hz
      have hdiff : DifferentiableAt ℝ (Function.uncurry w) z :=
        (hw.differentiableOn (by simp)).differentiableAt hnhds
      dsimp only
      rw [fderivWithin_of_mem_nhds hnhds]
      let L : Space →L[ℝ] ℝ × Space := ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ Space)
      have hemb : HasFDerivAt (fun y : Space => (z.1, y)) L z.2 :=
        (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
      have hcomp : HasFDerivAt (w z.1) ((fderiv ℝ (Function.uncurry w) z).comp L) z.2 :=
        by
          change HasFDerivAt (Function.uncurry w ∘ (fun y : Space => (z.1,y))) _ _
          exact hdiff.hasFDerivAt.comp z.2 hemb
      rw [dx, hcomp.fderiv]
      rfl
    exact hi'.norm.pow 2
  have heq : (fun z : ℝ × Space => gradSq (w z.1) z.2) =
      fun z => ‖dx (w z.1) 0 z.2‖ ^ 2 + (‖dx (w z.1) 1 z.2‖ ^ 2 + ‖dx (w z.1) 2 z.2‖ ^ 2) := by
    ext z; simp [gradSq, Fin.sum_univ_three, add_assoc]
  rw [heq]
  exact (hi_cont 0).add ((hi_cont 1).add (hi_cont 2))

set_option maxHeartbeats 400000 in
/-- Monotone exhaustion of `Ioo (-1) 0 ×ˢ univ` from uniform bounds on `Ioo (-1) t ×ˢ univ`
for all `t ∈ Ioo (-1) 0`. -/
theorem gradSq_open_top_of_subintervals {w : Velocity} {M : ℝ} (hM : 0 ≤ M)
    (hw_cont : ContinuousOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo (-1) 0 ×ˢ univ))
    (hsub : ∀ t ∈ Ioo (-1 : ℝ) 0,
      IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo (-1) t ×ˢ univ) volume ∧
      (∫ s in Ioo (-1) t, ∫ x : Space, gradSq (w s) x) ≤ M) :
    IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo (-1) 0 ×ˢ univ) volume ∧
    (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq (w s) x) ≤ M := by
  let t_seq : ℕ → ℝ := fun n => -1 / ((n : ℝ) + 2)
  have ht_in : ∀ n, t_seq n ∈ Ioo (-1 : ℝ) 0 := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [t_seq]
    constructor
    · rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ (by linarith)]
      linarith
    · rw [neg_div, neg_lt_zero]
      exact div_pos zero_lt_one (by linarith)
  have ht_mono : Monotone t_seq := by
    intro i j hij
    dsimp [t_seq]
    simp only [neg_div, neg_le_neg_iff]
    gcongr
  let T : ℕ → Set (ℝ × Space) := fun n => Ioo (-1 : ℝ) (t_seq n) ×ˢ univ
  have hT_meas : ∀ n, MeasurableSet (T n) := fun _ => measurableSet_Ioo.prod MeasurableSet.univ
  have hT_mono : Monotone T := fun _ _ hij =>
    prod_mono (Ioo_subset_Ioo_right (ht_mono hij)) Subset.rfl
  have hT_union : (⋃ n, T n) = Ioo (-1 : ℝ) 0 ×ˢ univ := by
    ext ⟨τ, x⟩
    simp only [T, mem_iUnion, mem_prod, mem_univ, and_true, mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨h1, h2.trans (ht_in n).2⟩
    · rintro ⟨h1, h2⟩
      have hpos : 0 < -τ := by linarith
      rcases exists_nat_gt (1 / (-τ)) with ⟨n, hn⟩
      refine ⟨n, h1, ?_⟩
      dsimp [t_seq]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hnd : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      rw [neg_div, lt_neg, div_lt_iff₀ hnd]
      have hn' : 1 / (-τ) < (n : ℝ) + 2 := hn.trans (by linarith)
      rw [div_lt_iff₀ hpos] at hn'
      linarith
  have hmeas_open : AEStronglyMeasurable (fun z : ℝ × Space => gradSq (w z.1) z.2)
      (volume.restrict (Ioo (-1) 0 ×ˢ univ)) :=
    hw_cont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hmct_open :
      (∫⁻ z in Ioo (-1) 0 ×ˢ univ, ENNReal.ofReal (gradSq (w z.1) z.2)) ≤ ENNReal.ofReal M := by
    rw [← hT_union, setLIntegral_iUnion_of_monotone hT_meas hT_mono _
      (by rw [hT_union]; exact ENNReal.measurable_ofReal.comp_aemeasurable hmeas_open.aemeasurable)]
    refine iSup_le fun n => ?_
    have hmn := hsub (t_seq n) (ht_in n)
    rw [← ofReal_integral_eq_lintegral_ofReal hmn.1
      (Eventually.of_forall fun z => gradSq_nonneg_split (w z.1) z.2),
      setIntegral_prod_univ hmn.1]
    exact ENNReal.ofReal_le_ofReal hmn.2
  have hgrad_int_open : IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2)
      (Ioo (-1) 0 ×ˢ univ) volume := by
    refine ⟨hmeas_open, ?_⟩
    change ∫⁻ z in Ioo (-1) 0 ×ˢ univ, ‖gradSq (w z.1) z.2‖ₑ < ⊤
    have heq_en : (∫⁻ z in Ioo (-1) 0 ×ˢ univ, ‖gradSq (w z.1) z.2‖ₑ) =
        ∫⁻ z in Ioo (-1) 0 ×ˢ univ, ENNReal.ofReal (gradSq (w z.1) z.2) := by
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (gradSq_nonneg_split (w z.1) z.2)]
    rw [heq_en]
    exact hmct_open.trans_lt ENNReal.ofReal_lt_top
  have hgrad_le_open : (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq (w s) x) ≤ M := by
    rw [← setIntegral_prod_univ hgrad_int_open, ← ENNReal.ofReal_le_ofReal_iff hM,
      ofReal_integral_eq_lintegral_ofReal hgrad_int_open
        (Eventually.of_forall fun z => gradSq_nonneg_split (w z.1) z.2)]
    exact hmct_open
  exact ⟨hgrad_int_open, hgrad_le_open⟩

set_option maxHeartbeats 550000 in
/-- Passage of the difference energy inequality down to initial time `-1` (and across the
entire open slab `Ioo (-1) 0`), covering both `J = Icc (-1) 0` and the open-top case
`J = Ico (-1) 0`. -/
theorem difference_energy_from_neg_one
    (hTest : IncompressibleEnergyTesting)
    {u v : Velocity} {p q : Pressure} {J : Set ℝ}
    (hu : ClassicalFlow u p J) (hv : ClassicalFlow v q (Ioc (-1) 0))
    (hJ_uniq : UniqueDiffOn ℝ J)
    (hJ_init : Icc (-1 : ℝ) (-1 / 2) ⊆ J) (hJ_Ioo : Ioo (-1 : ℝ) 0 ⊆ J)
    {w₀ : Space → Space} (hw₀ : MemLp w₀ 2 volume)
    (hconv : Tendsto (fun s => eLpNorm ((u - v) s - w₀) 2 volume) (𝓝[>] (-1)) (𝓝 0))
    {B_v : ℝ} (hBv_nn : 0 ≤ B_v) (hBv : ∀ s ∈ Ioc (-1 : ℝ) 0, ∀ x : Space, ‖v s x‖ ≤ B_v) :
    let w := u - v
    Tendsto (fun s => energy (w s) univ) (𝓝[>] (-1)) (𝓝 (energy w₀ univ)) ∧
    (∀ t ∈ J ∩ Ioc (-1 : ℝ) 0,
      MemLp (w t) 2 volume ∧
      Integrable (fun x : Space => ‖w t x‖ ^ 2) volume ∧
      IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo (-1) t ×ˢ univ) volume ∧
      energy (w t) univ + (∫ s in Ioo (-1) t, ∫ x : Space, gradSq (w s) x) ≤
        Real.exp (B_v ^ 2) * energy w₀ univ) ∧
    IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo (-1) 0 ×ˢ univ) volume ∧
    (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq (w s) x) ≤ Real.exp (B_v ^ 2) * energy w₀ univ := by
  intro w
  have hw_memLp_ev : ∀ᶠ s in 𝓝[>] (-1 : ℝ), MemLp (w s) 2 volume := by
    have hmem : Ioo (-1 : ℝ) (-1 / 2) ∈ 𝓝[>] (-1 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio (-1 / 2 : ℝ), Iio_mem_nhds (by norm_num), fun s hs => ⟨hs.2, hs.1⟩⟩
    filter_upwards [hmem] with s hs
    have hu_s : MemLp (u s) 2 volume :=
      hu.smoothFiniteEnergy_u.memLp_slice (hJ_init ⟨hs.1.le, hs.2.le⟩)
    have hv_s : MemLp (v s) 2 volume :=
      hv.smoothFiniteEnergy_u.memLp_slice ⟨hs.1, hs.2.le.trans (by norm_num)⟩
    exact hu_s.sub hv_s
  have hE_tend : Tendsto (fun s => energy (w s) univ) (𝓝[>] (-1)) (𝓝 (energy w₀ univ)) :=
    tendsto_energy_of_tendsto_eLpNorm_sub hw₀ hw_memLp_ev hconv
  have hw_cont_open : ContinuousOn (fun z : ℝ × Space => gradSq (w z.1) z.2)
      (Ioo (-1) 0 ×ˢ univ) :=
    continuousOn_gradSq_Ioo ((hu.velocity.mono (prod_mono hJ_Ioo Subset.rfl)).sub
      (hv.velocity.mono (prod_mono Ioo_subset_Ioc_self Subset.rfl)))
  have hmain_t : ∀ t ∈ J ∩ Ioc (-1 : ℝ) 0,
      MemLp (w t) 2 volume ∧
      Integrable (fun x : Space => ‖w t x‖ ^ 2) volume ∧
      IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo (-1) t ×ˢ univ) volume ∧
      energy (w t) univ + (∫ s in Ioo (-1) t, ∫ x : Space, gradSq (w s) x) ≤
        Real.exp (B_v ^ 2) * energy w₀ univ := by
    intro t ⟨htJ, htIoc⟩
    have ht_le_zero : t ≤ 0 := htIoc.2
    have hwt_mem : MemLp (w t) 2 volume :=
      (hu.smoothFiniteEnergy_u.memLp_slice htJ).sub (hv.smoothFiniteEnergy_u.memLp_slice htIoc)
    have hwt_int : Integrable (fun x : Space => ‖w t x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hwt_mem.aestronglyMeasurable).mp hwt_mem
    have hIcc_J : ∀ s ∈ Ioo (-1 : ℝ) t, Icc s t ⊆ J := by
      intro s hs τ hτ
      rcases eq_or_lt_of_le hτ.2 with rfl | hτt
      · exact htJ
      · exact hJ_Ioo ⟨hs.1.trans_le hτ.1, hτt.trans_le ht_le_zero⟩
    have haway : ∀ s ∈ Ioo (-1 : ℝ) t,
        IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo s t ×ˢ univ) volume ∧
        energy (w t) univ + (∫ τ in Ioo s t, ∫ x : Space, gradSq (w τ) x) ≤
          Real.exp (B_v ^ 2) * energy (w s) univ := by
      intro s hs
      have hsub₁ : Icc s t ⊆ J := hIcc_J s hs
      have hsub₂ : Icc s t ⊆ Ioc (-1 : ℝ) 0 := fun τ hτ =>
        ⟨hs.1.trans_le hτ.1, hτ.2.trans ht_le_zero⟩
      have hg := difference_energy_gronwall_away hTest hu hv hJ_uniq
        (uniqueDiffOn_Ioc (-1) 0) hs.2 hsub₁ hsub₂ hBv_nn
        (fun τ hτ x => hBv τ (hsub₂ hτ) x) t ⟨hs.2.le, le_rfl⟩
      refine ⟨hg.1, hg.2.trans ?_⟩
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (energy_univ_nonneg _)
      have hlen : t - s ≤ 1 := by linarith [hs.1, ht_le_zero]
      nlinarith [sq_nonneg B_v]
    have hEt_le : energy (w t) univ ≤ Real.exp (B_v ^ 2) * energy w₀ univ := by
      have htend_rhs : Tendsto (fun s => Real.exp (B_v ^ 2) * energy (w s) univ)
          (𝓝[>] (-1)) (𝓝 (Real.exp (B_v ^ 2) * energy w₀ univ)) :=
        hE_tend.const_mul _
      refine ge_of_tendsto htend_rhs ?_
      have hmem : Ioo (-1 : ℝ) t ∈ 𝓝[>] (-1 : ℝ) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Iio t, Iio_mem_nhds htIoc.1, fun s hs => ⟨hs.2, hs.1⟩⟩
      filter_upwards [hmem] with s hs
      have hgrad_nn : 0 ≤ ∫ τ in Ioo s t, ∫ x : Space, gradSq (w τ) x :=
        setIntegral_nonneg measurableSet_Ioo fun τ _ =>
          integral_nonneg fun x => gradSq_nonneg_split (w τ) x
      linarith [(haway s hs).2]
    let s_seq : ℕ → ℝ := fun n => -1 + (t + 1) / ((n : ℝ) + 2)
    have hs_in : ∀ n, s_seq n ∈ Ioo (-1 : ℝ) t := by
      intro n
      have hpos : 0 < t + 1 := by linarith [htIoc.1]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith
      constructor
      · dsimp [s_seq]; linarith [div_pos hpos (by linarith : (0 : ℝ) < (n : ℝ) + 2)]
      · dsimp [s_seq]
        have hlt : (t + 1) / ((n : ℝ) + 2) < t + 1 := div_lt_self hpos hd
        linarith
    have hs_anti : Antitone s_seq := by
      intro i j hij
      dsimp [s_seq]
      have hpos : 0 ≤ t + 1 := by linarith [htIoc.1]
      gcongr
    have hs_tend : Tendsto s_seq atTop (𝓝[>] (-1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => (hs_in n).1⟩
      have h0 : Tendsto (fun n : ℕ => -1 + (t + 1) / ((n : ℝ) + 2)) atTop (𝓝 (-1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using h0
    let S : ℕ → Set (ℝ × Space) := fun n => Ioo (s_seq n) t ×ˢ univ
    have hS_meas : ∀ n, MeasurableSet (S n) := fun _ => measurableSet_Ioo.prod MeasurableSet.univ
    have hS_mono : Monotone S := fun _ _ hij =>
      prod_mono (Ioo_subset_Ioo_left (hs_anti hij)) Subset.rfl
    have hS_union : (⋃ n, S n) = Ioo (-1 : ℝ) t ×ˢ univ := by
      ext ⟨τ, x⟩
      simp only [S, mem_iUnion, mem_prod, mem_univ, and_true, mem_Ioo]
      constructor
      · rintro ⟨n, h1, h2⟩
        exact ⟨(hs_in n).1.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hpos : 0 < τ + 1 := by linarith
        rcases exists_nat_gt ((t + 1) / (τ + 1)) with ⟨n, hn⟩
        refine ⟨n, ?_, h2⟩
        dsimp [s_seq]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hnd : (0 : ℝ) < (n : ℝ) + 2 := by linarith
        have hlt : (t + 1) / ((n : ℝ) + 2) < τ + 1 := by
          rw [div_lt_iff₀ hnd]
          have hn' : (t + 1) / (τ + 1) < (n : ℝ) + 2 := hn.trans (by linarith)
          rw [div_lt_iff₀ hpos] at hn'
          linarith
        linarith
    have hmeas_t : AEStronglyMeasurable (fun z : ℝ × Space => gradSq (w z.1) z.2)
        (volume.restrict (Ioo (-1) t ×ˢ univ)) :=
      (hw_cont_open.mono
        (prod_mono (Ioo_subset_Ioo_right ht_le_zero) Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    have hmct : (∫⁻ z in Ioo (-1) t ×ˢ univ, ENNReal.ofReal (gradSq (w z.1) z.2)) =
        ⨆ n, ∫⁻ z in S n, ENNReal.ofReal (gradSq (w z.1) z.2) := by
      rw [← hS_union]
      refine setLIntegral_iUnion_of_monotone hS_meas hS_mono _ ?_
      rw [hS_union]
      exact ENNReal.measurable_ofReal.comp_aemeasurable hmeas_t.aemeasurable
    have hbound_n : ∀ n,
        ∫⁻ z in S n, ENNReal.ofReal (gradSq (w z.1) z.2) ≤
          ENNReal.ofReal (Real.exp (B_v ^ 2) * energy (w (s_seq n)) univ - energy (w t) univ) := by
      intro n
      have haw := haway (s_seq n) (hs_in n)
      rw [← ofReal_integral_eq_lintegral_ofReal haw.1
        (Eventually.of_forall fun z => gradSq_nonneg_split (w z.1) z.2),
        setIntegral_prod_univ haw.1]
      exact ENNReal.ofReal_le_ofReal (by linarith [haw.2])
    have hsup_le : (∫⁻ z in Ioo (-1) t ×ˢ univ, ENNReal.ofReal (gradSq (w z.1) z.2)) ≤
        ENNReal.ofReal (Real.exp (B_v ^ 2) * energy w₀ univ - energy (w t) univ) := by
      rw [hmct, iSup_le_iff]
      intro n
      have hmono_L : Monotone (fun k => ∫⁻ z in S k, ENNReal.ofReal (gradSq (w z.1) z.2)) :=
        fun _ _ hij => lintegral_mono_set (hS_mono hij)
      have htend_rhs : Tendsto
          (fun k => ENNReal.ofReal
            (Real.exp (B_v ^ 2) * energy (w (s_seq k)) univ - energy (w t) univ))
          atTop (𝓝 (ENNReal.ofReal
            (Real.exp (B_v ^ 2) * energy w₀ univ - energy (w t) univ))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((hE_tend.comp hs_tend).const_mul _).sub tendsto_const_nhds)
      refine ge_of_tendsto htend_rhs ?_
      filter_upwards [eventually_ge_atTop n] with k hk
      exact (hmono_L hk).trans (hbound_n k)
    have hgrad_int_t : IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2)
        (Ioo (-1) t ×ˢ univ) volume := by
      refine ⟨hmeas_t, ?_⟩
      change ∫⁻ z in Ioo (-1) t ×ˢ univ, ‖gradSq (w z.1) z.2‖ₑ < ⊤
      have heq_en : (∫⁻ z in Ioo (-1) t ×ˢ univ, ‖gradSq (w z.1) z.2‖ₑ) =
          ∫⁻ z in Ioo (-1) t ×ˢ univ, ENNReal.ofReal (gradSq (w z.1) z.2) := by
        refine lintegral_congr fun z => ?_
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (gradSq_nonneg_split (w z.1) z.2)]
      rw [heq_en]
      exact hsup_le.trans_lt ENNReal.ofReal_lt_top
    have hboch_t :
        (∫ τ in Ioo (-1) t, ∫ x : Space, gradSq (w τ) x) ≤
          Real.exp (B_v ^ 2) * energy w₀ univ - energy (w t) univ := by
      have hnn : 0 ≤ Real.exp (B_v ^ 2) * energy w₀ univ - energy (w t) univ := by linarith
      rw [← setIntegral_prod_univ hgrad_int_t, ← ENNReal.ofReal_le_ofReal_iff hnn,
        ofReal_integral_eq_lintegral_ofReal hgrad_int_t
          (Eventually.of_forall fun z => gradSq_nonneg_split (w z.1) z.2)]
      exact hsup_le
    exact ⟨hwt_mem, hwt_int, hgrad_int_t, by linarith⟩
  have hopen := gradSq_open_top_of_subintervals
    (mul_nonneg (Real.exp_nonneg _) (energy_univ_nonneg w₀)) hw_cont_open fun t ht => by
      have hmt := hmain_t t ⟨hJ_Ioo ht, Ioo_subset_Ioc_self ht⟩
      exact ⟨hmt.2.2.1, by linarith [hmt.2.2.2, energy_univ_nonneg (w t)]⟩
  exact ⟨hE_tend, hmain_t, hopen.1, hopen.2⟩

/-! ## Spatial `L²`–`L⁶` interpolation and space-time `L^(10/3)` estimate on `Ioo (-1) 0` -/

/-- Spatial Hölder interpolation between `L²(ℝ³)` and `L⁶(ℝ³)` combined with 3D Sobolev
embedding `H¹(ℝ³) ↪ L⁶(ℝ³)`: `∫ ‖g‖^(10/3) ≤ C_Sob² * (energy g univ)^(2/3) * ∫ gradSq g`. -/
theorem spatial_L10_3_le_energy_gradSq
    {C_Sob : ℝ} (hC_Sob : 0 < C_Sob)
    (hSob : ∀ g : Space → Space, ContDiff ℝ ∞ g → MemLp g 2 volume →
      Integrable (fun x : Space => gradSq g x) volume →
      MemLp g 6 volume ∧
        (eLpNorm g 6 volume).toReal ≤ C_Sob * Real.sqrt (∫ x : Space, gradSq g x))
    {g : Space → Space} (hg_cd : ContDiff ℝ ∞ g) (hg_L2 : MemLp g 2 volume)
    (hg_grad : Integrable (fun x : Space => gradSq g x) volume) :
    (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (10 / 3 : ℝ))) ≤
      ENNReal.ofReal (C_Sob ^ 2 * (energy g univ) ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq g x) ∧
    Integrable (fun x : Space => ‖g x‖ ^ (10 / 3 : ℝ)) volume ∧
    (∫ x : Space, ‖g x‖ ^ (10 / 3 : ℝ)) ≤
      C_Sob ^ 2 * (energy g univ) ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq g x := by
  rcases hSob g hg_cd hg_L2 hg_grad with ⟨hg_L6, hg_L6_bound⟩
  have hG_nn : 0 ≤ ∫ x : Space, gradSq g x := integral_nonneg fun x => gradSq_nonneg_split g x
  have hE_nn : 0 ≤ energy g univ := energy_univ_nonneg g
  have hL2_lint : (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (2 : ℝ))) =
      ENNReal.ofReal (energy g univ) := by
    have hg_sq : Integrable (fun x : Space => ‖g x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hg_L2.aestronglyMeasurable).mp hg_L2
    have heq : (fun x : Space => ENNReal.ofReal (‖g x‖ ^ (2 : ℝ))) =
        fun x : Space => ENNReal.ofReal (‖g x‖ ^ 2) := by
      ext x; rw [Real.rpow_two]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hg_sq
      (Eventually.of_forall fun _ => sq_nonneg _), energy, Measure.restrict_univ]
  have hL6_lint : (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (6 : ℝ))) ^ (1 / 3 : ℝ) ≤
      ENNReal.ofReal (C_Sob ^ 2 * ∫ x : Space, gradSq g x) := by
    have h6_fin : eLpNorm g 6 volume ≠ ⊤ :=
      ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mp hg_L6).ne
    have h6_repr : eLpNorm g 6 volume =
        (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (6 : ℝ))) ^ (1 / 6 : ℝ) := by
      have hr := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (6 : ℝ≥0∞) ≠ 0)
        (by norm_num : (6 : ℝ≥0∞) ≠ ⊤) hg_L6.aestronglyMeasurable
      have h6_toReal : (6 : ℝ≥0∞).toReal = 6 := by norm_num
      rw [hr, h6_toReal]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    have h6_le : eLpNorm g 6 volume ≤
        ENNReal.ofReal (C_Sob * Real.sqrt (∫ x : Space, gradSq g x)) := by
      rw [← ENNReal.ofReal_toReal h6_fin]
      exact ENNReal.ofReal_le_ofReal hg_L6_bound
    calc (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (6 : ℝ))) ^ (1 / 3 : ℝ)
        = (eLpNorm g 6 volume) ^ (2 : ℝ) := by
            rw [h6_repr, ← ENNReal.rpow_mul]; norm_num
      _ ≤ (ENNReal.ofReal (C_Sob * Real.sqrt (∫ x : Space, gradSq g x))) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow h6_le zero_le_two
      _ = ENNReal.ofReal (C_Sob ^ 2 * ∫ x : Space, gradSq g x) := by
            have hnn : 0 ≤ C_Sob * Real.sqrt (∫ x : Space, gradSq g x) :=
              mul_nonneg hC_Sob.le (Real.sqrt_nonneg _)
            rw [ENNReal.ofReal_rpow_of_nonneg hnn zero_le_two, Real.rpow_two,
              mul_pow, Real.sq_sqrt hG_nn]
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
  let f₁ : Space → ℝ≥0∞ := fun x => ENNReal.ofReal (‖g x‖ ^ (4 / 3 : ℝ))
  let f₂ : Space → ℝ≥0∞ := fun x => ENNReal.ofReal (‖g x‖ ^ (2 : ℝ))
  have hf₁_meas : AEMeasurable f₁ volume :=
    (ENNReal.continuous_ofReal.comp
      (hg_cd.continuous.norm.rpow_const fun _ => Or.inr (by norm_num))).measurable.aemeasurable
  have hf₂_meas : AEMeasurable f₂ volume :=
    (ENNReal.continuous_ofReal.comp
      (hg_cd.continuous.norm.rpow_const fun _ => Or.inr (by norm_num))).measurable.aemeasurable
  have hprod_eq : (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (10 / 3 : ℝ))) =
      ∫⁻ x : Space, (f₁ * f₂) x := by
    refine lintegral_congr fun x => ?_
    dsimp [f₁, f₂]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_add' (norm_nonneg _) (by norm_num)]
    norm_num
  have hf₁_p : (∫⁻ x : Space, f₁ x ^ (3 / 2 : ℝ)) = ENNReal.ofReal (energy g univ) := by
    rw [← hL2_lint]
    refine lintegral_congr fun x => ?_
    dsimp [f₁]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hf₂_q : (∫⁻ x : Space, f₂ x ^ (3 : ℝ)) =
      ∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (6 : ℝ)) := by
    refine lintegral_congr fun x => ?_
    dsimp [f₂]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hlint : (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (10 / 3 : ℝ))) ≤
      ENNReal.ofReal (C_Sob ^ 2 * (energy g univ) ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq g x) := by
    calc ∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (10 / 3 : ℝ))
        = ∫⁻ x : Space, (f₁ * f₂) x := hprod_eq
      _ ≤ (∫⁻ x : Space, f₁ x ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) *
            (∫⁻ x : Space, f₂ x ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf₁_meas hf₂_meas
      _ ≤ ENNReal.ofReal ((energy g univ) ^ (2 / 3 : ℝ)) *
            ENNReal.ofReal (C_Sob ^ 2 * ∫ x : Space, gradSq g x) := by
          rw [hf₁_p, hf₂_q, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num,
            ENNReal.ofReal_rpow_of_nonneg hE_nn (by norm_num)]
          gcongr
      _ = ENNReal.ofReal
            (C_Sob ^ 2 * (energy g univ) ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq g x) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hE_nn _)]
          ring_nf
  have hcont_10_3 : Continuous (fun x : Space => ‖g x‖ ^ (10 / 3 : ℝ)) :=
    hg_cd.continuous.norm.rpow_const fun _ => Or.inr (by norm_num)
  have hint_10_3 : Integrable (fun x : Space => ‖g x‖ ^ (10 / 3 : ℝ)) volume := by
    refine ⟨hcont_10_3.aestronglyMeasurable, ?_⟩
    change ∫⁻ x : Space, ‖‖g x‖ ^ (10 / 3 : ℝ)‖ₑ < ⊤
    have heq : (∫⁻ x : Space, ‖‖g x‖ ^ (10 / 3 : ℝ)‖ₑ) =
        ∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (10 / 3 : ℝ)) := by
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [heq]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hboch : (∫ x : Space, ‖g x‖ ^ (10 / 3 : ℝ)) ≤
      C_Sob ^ 2 * (energy g univ) ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq g x := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      hcont_10_3.aestronglyMeasurable]
    have hnn : 0 ≤ C_Sob ^ 2 * (energy g univ) ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq g x :=
      mul_nonneg (mul_nonneg (sq_nonneg C_Sob) (Real.rpow_nonneg hE_nn _)) hG_nn
    calc (∫⁻ x : Space, ENNReal.ofReal (‖g x‖ ^ (10 / 3 : ℝ))).toReal
        ≤ (ENNReal.ofReal
            (C_Sob ^ 2 * (energy g univ) ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq g x)).toReal :=
          (ENNReal.toReal_le_toReal (hlint.trans_lt ENNReal.ofReal_lt_top).ne
            ENNReal.ofReal_ne_top).mpr hlint
      _ = C_Sob ^ 2 * (energy g univ) ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq g x :=
          ENNReal.toReal_ofReal hnn
  exact ⟨hlint, hint_10_3, hboch⟩

/-- Space-time `L^(10/3)` estimate on `Ioo (-1) 0 × ℝ³` from uniform slice energy `≤ M_E`
and space-time gradient dissipation `≤ M_G`. -/
theorem spacetime_L10_3_le_of_energy_gradSq
    {C_Sob : ℝ} (hC_Sob : 0 < C_Sob)
    (hSob_fn : ∀ g : Space → Space, ContDiff ℝ ∞ g → MemLp g 2 volume →
      Integrable (fun x : Space => gradSq g x) volume →
      MemLp g 6 volume ∧
        (eLpNorm g 6 volume).toReal ≤ C_Sob * Real.sqrt (∫ x : Space, gradSq g x))
    {w : Velocity} {M_E M_G : ℝ}
    (hw_smooth : smooth w univ (Ioo (-1) 0))
    (hME_nn : 0 ≤ M_E) (hMG_nn : 0 ≤ M_G)
    (hw_E : ∀ s ∈ Ioo (-1 : ℝ) 0, MemLp (w s) 2 volume ∧ energy (w s) univ ≤ M_E)
    (hw_G_int : IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioo (-1) 0 ×ˢ univ) volume)
    (hw_G_le : (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq (w s) x) ≤ M_G) :
      IntegrableOn (fun z : ℝ × Space => ‖w z.1 z.2‖ ^ (10 / 3 : ℝ))
        (Ioo (-1) 0 ×ˢ univ) volume ∧
      (∫ z in Ioo (-1) 0 ×ˢ univ, ‖w z.1 z.2‖ ^ (10 / 3 : ℝ)) =
        (∫ s in Ioo (-1) 0, ∫ x : Space, ‖w s x‖ ^ (10 / 3 : ℝ)) ∧
      (∫ s in Ioo (-1) 0, ∫ x : Space, ‖w s x‖ ^ (10 / 3 : ℝ)) ≤
        C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ) * M_G := by
  have hcont_open : ContinuousOn (fun z : ℝ × Space => ‖w z.1 z.2‖ ^ (10 / 3 : ℝ))
      (Ioo (-1) 0 ×ˢ univ) :=
    (hw_smooth.continuousOn.norm).rpow_const fun _ _ => Or.inr (by norm_num)
  have hmeas_open : AEStronglyMeasurable (fun z : ℝ × Space => ‖w z.1 z.2‖ ^ (10 / 3 : ℝ))
      (volume.restrict (Ioo (-1) 0 ×ˢ univ)) :=
    hcont_open.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hae_grad : ∀ᵐ s ∂(volume.restrict (Ioo (-1 : ℝ) 0)),
      Integrable (fun x : Space => gradSq (w s) x) volume :=
    (integrable_prod_iff (integrable_prod_of_integrableOn hw_G_int).aestronglyMeasurable).mp
      (integrable_prod_of_integrableOn hw_G_int) |>.1
  have hG_aemeas : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (gradSq (w z.1) z.2))
      (volume.restrict (Ioo (-1) 0 ×ˢ univ)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hw_G_int.aestronglyMeasurable.aemeasurable
  have hG_lint_le :
      (∫⁻ s in Ioo (-1) 0, ∫⁻ x : Space, ENNReal.ofReal (gradSq (w s) x)) ≤
        ENNReal.ofReal M_G := by
    rw [← setLIntegral_prod_univ (F := fun z : ℝ × Space => ENNReal.ofReal (gradSq (w z.1) z.2))
      hG_aemeas,
      ← ofReal_integral_eq_lintegral_ofReal hw_G_int
        (Eventually.of_forall fun z => gradSq_nonneg_split (w z.1) z.2),
      setIntegral_prod_univ hw_G_int]
    exact ENNReal.ofReal_le_ofReal hw_G_le
  have hslice_ae : ∀ᵐ s ∂(volume.restrict (Ioo (-1 : ℝ) 0)),
      (∫⁻ x : Space, ENNReal.ofReal (‖w s x‖ ^ (10 / 3 : ℝ))) ≤
        ENNReal.ofReal (C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ)) *
          ∫⁻ x : Space, ENNReal.ofReal (gradSq (w s) x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_grad] with s hs hs_grad
    have hw_cd : ContDiff ℝ ∞ (w s) := by
      have hemb : ContDiff ℝ ∞ (fun x : Space => (s, x)) := contDiff_const.prodMk contDiff_id
      exact hw_smooth.comp_contDiff hemb fun _ => ⟨hs, trivial⟩
    have hsp := spatial_L10_3_le_energy_gradSq hC_Sob hSob_fn hw_cd (hw_E s hs).1 hs_grad
    have hG_s_nn : 0 ≤ ∫ x : Space, gradSq (w s) x :=
      integral_nonneg fun x => gradSq_nonneg_split (w s) x
    have hG_s_eq : ENNReal.ofReal (∫ x : Space, gradSq (w s) x) =
        ∫⁻ x : Space, ENNReal.ofReal (gradSq (w s) x) :=
      ofReal_integral_eq_lintegral_ofReal hs_grad
        (Eventually.of_forall fun x => gradSq_nonneg_split (w s) x)
    have hE_pow : (energy (w s) univ) ^ (2 / 3 : ℝ) ≤ M_E ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (energy_univ_nonneg (w s)) (hw_E s hs).2 (by norm_num)
    calc ∫⁻ x : Space, ENNReal.ofReal (‖w s x‖ ^ (10 / 3 : ℝ))
        ≤ ENNReal.ofReal
            (C_Sob ^ 2 * (energy (w s) univ) ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq (w s) x) :=
          hsp.1
      _ ≤ ENNReal.ofReal (C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ) * ∫ x : Space, gradSq (w s) x) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hE_pow (sq_nonneg C_Sob)) hG_s_nn
      _ = ENNReal.ofReal (C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ)) *
            ∫⁻ x : Space, ENNReal.ofReal (gradSq (w s) x) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg C_Sob) (Real.rpow_nonneg hME_nn _)),
            hG_s_eq]
  have h10_aemeas : AEMeasurable
      (fun z : ℝ × Space => ENNReal.ofReal (‖w z.1 z.2‖ ^ (10 / 3 : ℝ)))
      (volume.restrict (Ioo (-1) 0 ×ˢ univ)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hmeas_open.aemeasurable
  have hjoint_lint :
      (∫⁻ z in Ioo (-1) 0 ×ˢ univ, ENNReal.ofReal (‖w z.1 z.2‖ ^ (10 / 3 : ℝ))) ≤
        ENNReal.ofReal (C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ) * M_G) := by
    rw [setLIntegral_prod_univ
      (F := fun z : ℝ × Space => ENNReal.ofReal (‖w z.1 z.2‖ ^ (10 / 3 : ℝ))) h10_aemeas]
    calc ∫⁻ s in Ioo (-1) 0, ∫⁻ x : Space, ENNReal.ofReal (‖w s x‖ ^ (10 / 3 : ℝ))
        ≤ ∫⁻ s in Ioo (-1) 0,
            ENNReal.ofReal (C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ)) *
              ∫⁻ x : Space, ENNReal.ofReal (gradSq (w s) x) :=
          lintegral_mono_ae hslice_ae
      _ = ENNReal.ofReal (C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ)) *
            ∫⁻ s in Ioo (-1) 0, ∫⁻ x : Space, ENNReal.ofReal (gradSq (w s) x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ)) * ENNReal.ofReal M_G := by
          gcongr
      _ = ENNReal.ofReal (C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ) * M_G) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg C_Sob) (Real.rpow_nonneg hME_nn _))]
  have hint_joint : IntegrableOn (fun z : ℝ × Space => ‖w z.1 z.2‖ ^ (10 / 3 : ℝ))
      (Ioo (-1) 0 ×ˢ univ) volume := by
    refine ⟨hmeas_open, ?_⟩
    change ∫⁻ z in Ioo (-1) 0 ×ˢ univ, ‖‖w z.1 z.2‖ ^ (10 / 3 : ℝ)‖ₑ < ⊤
    have heq : (∫⁻ z in Ioo (-1) 0 ×ˢ univ, ‖‖w z.1 z.2‖ ^ (10 / 3 : ℝ)‖ₑ) =
        ∫⁻ z in Ioo (-1) 0 ×ˢ univ, ENNReal.ofReal (‖w z.1 z.2‖ ^ (10 / 3 : ℝ)) := by
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [heq]
    exact hjoint_lint.trans_lt ENNReal.ofReal_lt_top
  have hprod_eq : (∫ z in Ioo (-1) 0 ×ˢ univ, ‖w z.1 z.2‖ ^ (10 / 3 : ℝ)) =
      ∫ s in Ioo (-1) 0, ∫ x : Space, ‖w s x‖ ^ (10 / 3 : ℝ) :=
    setIntegral_prod_univ hint_joint
  have hboch : (∫ s in Ioo (-1) 0, ∫ x : Space, ‖w s x‖ ^ (10 / 3 : ℝ)) ≤
      C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ) * M_G := by
    rw [← hprod_eq,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) hmeas_open]
    have hnn : 0 ≤ C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ) * M_G :=
      mul_nonneg (mul_nonneg (sq_nonneg C_Sob) (Real.rpow_nonneg hME_nn _)) hMG_nn
    calc (∫⁻ z in Ioo (-1) 0 ×ˢ univ, ENNReal.ofReal (‖w z.1 z.2‖ ^ (10 / 3 : ℝ))).toReal
        ≤ (ENNReal.ofReal (C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ) * M_G)).toReal :=
          (ENNReal.toReal_le_toReal (hjoint_lint.trans_lt ENNReal.ofReal_lt_top).ne
            ENNReal.ofReal_ne_top).mpr hjoint_lint
      _ = C_Sob ^ 2 * M_E ^ (2 / 3 : ℝ) * M_G := ENNReal.toReal_ofReal hnn
  exact ⟨hint_joint, hprod_eq, hboch⟩

/-! ## Main Calderón mild splitting theorems (closed-top, open-top for Section 7, and `L³` tail) -/

/-- General Calderón mild splitting reduction from solenoidal truncation `f_low` on either
time slab `J = Icc (-1) 0` or the open-top slab `J = Ico (-1) 0` (Section 7 / Corollary 4.2).
Produces the bounded mild solution `v` (`smallMild v a₀` and `‖v‖ ≤ 2 Ctr a`), initial `L²`
convergence of `w = u - v` at `-1`, energy + gradient bound `≤ C * H` (with
`H = tailEnergy (u (-1)) a`), and `∫∫_{Ioo (-1) 0 × ℝ³} ‖w‖^(10/3) ≤ C * H^(5/3)`. -/
theorem mild_splitting_general
    (hMild : MildContraction)
    (hTest : IncompressibleEnergyTesting)
    (hSob : Sobolev3D)
    (Ctr : ℝ) (hCtr : 0 < Ctr) :
    ∃ ε_mild C : ℝ, 0 < ε_mild ∧ 0 < C ∧
      ∀ (a a₀ : ℝ) (u : Velocity) (p : Pressure) (J : Set ℝ) (f_low : Space → Space),
        0 < a → Ctr * a ≤ ε_mild → 2 * (Ctr * a) ≤ a₀ →
        (J = Icc (-1) 0 ∨ J = Ico (-1) 0) →
        ClassicalFlow u p J →
        SolenoidalTruncationData (u (-1)) f_low a Ctr →
        let H := tailEnergy (u (-1)) a
        ∃ (v : Velocity) (q : Pressure),
          ClassicalFlow v q (Ioc (-1) 0) ∧
          smallMild v a₀ ∧
          (∀ t ∈ Ioc (-1 : ℝ) 0, ∀ x : Space, ‖v t x‖ ≤ 2 * (Ctr * a)) ∧
          Tendsto (fun s => eLpNorm ((u - v) s - (u (-1) - f_low)) 2 volume)
            (𝓝[>] (-1)) (𝓝 0) ∧
          Tendsto (fun s => energy ((u - v) s) univ)
            (𝓝[>] (-1)) (𝓝 (energy (u (-1) - f_low) univ)) ∧
          (∀ t ∈ J ∩ Ioc (-1 : ℝ) 0,
            Integrable (fun x : Space => ‖(u - v) t x‖ ^ 2) volume ∧
            IntegrableOn (fun z : ℝ × Space => gradSq ((u - v) z.1) z.2)
              (Ioo (-1) t ×ˢ univ) volume ∧
            energy ((u - v) t) univ +
              (∫ s in Ioo (-1) t, ∫ x : Space, gradSq ((u - v) s) x) ≤ C * H) ∧
          IntegrableOn (fun z : ℝ × Space => gradSq ((u - v) z.1) z.2)
            (Ioo (-1) 0 ×ˢ univ) volume ∧
          (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq ((u - v) s) x) ≤ C * H ∧
          (∀ t ∈ Ioo (-1 : ℝ) 0,
            energy ((u - v) t) univ +
              (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq ((u - v) s) x) ≤ C * H) ∧
          IntegrableOn (fun z : ℝ × Space => ‖(u - v) z.1 z.2‖ ^ (10 / 3 : ℝ))
            (Ioo (-1) 0 ×ˢ univ) volume ∧
          (∫ z in Ioo (-1) 0 ×ˢ univ, ‖(u - v) z.1 z.2‖ ^ (10 / 3 : ℝ)) =
            (∫ s in Ioo (-1) 0, ∫ x : Space, ‖(u - v) s x‖ ^ (10 / 3 : ℝ)) ∧
          (∫ s in Ioo (-1) 0, ∫ x : Space, ‖(u - v) s x‖ ^ (10 / 3 : ℝ)) ≤
            C * H ^ (5 / 3 : ℝ) := by
  rcases hMild with ⟨ε_mild, hε_pos, hMild_fn⟩
  rcases hSob with ⟨C_Sob, hC_Sob, hSob_fn⟩
  let C₁ : ℝ := Real.exp ((2 * ε_mild) ^ 2) * Ctr
  let C : ℝ := max (2 * C₁) (C_Sob ^ 2 * C₁ ^ (5 / 3 : ℝ))
  have hC₁_pos : 0 < C₁ := mul_pos (Real.exp_pos _) hCtr
  have hC_pos : 0 < C := lt_max_of_lt_left (by linarith)
  refine ⟨ε_mild, C, hε_pos, hC_pos, ?_⟩
  intro a a₀ u p J f_low ha hCa_le h2Ca_le hJ_cases hu htr H
  have hB_nn : 0 ≤ Ctr * a := mul_nonneg hCtr.le ha.le
  rcases hMild_fn (-1) (Ctr * a) f_low hB_nn hCa_le
    htr.measurable htr.memLp htr.ae_bound htr.solenoidal with
    ⟨v, q, hv_flow, hv_bdd, hv_eq, hv_tend⟩
  have h10 : (-1 : ℝ) + 1 = 0 := by norm_num
  rw [h10] at hv_flow hv_bdd hv_eq
  have hv_small : smallMild v a₀ := by
    refine ⟨hv_flow.velocity, fun t ht x => (hv_bdd t ht x).trans h2Ca_le,
      f_low, htr.measurable, ⟨Ctr * a, htr.ae_bound⟩, fun t ht x i => ?_⟩
    have hEq := hv_eq t ht x i
    have ht1 : t - (-1 : ℝ) = t + 1 := by ring
    rw [ht1] at hEq
    exact hEq
  have hJ_uniq : UniqueDiffOn ℝ J := by
    rcases hJ_cases with rfl | rfl
    · exact uniqueDiffOn_Icc (by norm_num)
    · exact uniqueDiffOn_Ico (-1) 0
  have hJ_init : Icc (-1 : ℝ) (-1 / 2) ⊆ J := by
    rcases hJ_cases with rfl | rfl <;>
      exact fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hJ_Ioo : Ioo (-1 : ℝ) 0 ⊆ J := by
    rcases hJ_cases with rfl | rfl
    · exact Ioo_subset_Icc_self
    · exact Ioo_subset_Ico_self
  have hm1_in_J : (-1 : ℝ) ∈ J := hJ_init ⟨le_rfl, by norm_num⟩
  have hu_tend : Tendsto (fun s => eLpNorm (u s - u (-1)) 2 volume) (𝓝[>] (-1)) (𝓝 0) :=
    hu.tendsto_eLpNorm_initial hJ_uniq hJ_init
  have hw₀_mem : MemLp (u (-1) - f_low) 2 volume :=
    (hu.smoothFiniteEnergy_u.memLp_slice hm1_in_J).sub htr.memLp
  have hw_tend : Tendsto (fun s => eLpNorm ((u - v) s - (u (-1) - f_low)) 2 volume)
      (𝓝[>] (-1)) (𝓝 0) := by
    have hsum : Tendsto
        (fun s => eLpNorm (u s - u (-1)) 2 volume + eLpNorm (v s - f_low) 2 volume)
        (𝓝[>] (-1)) (𝓝 (0 + 0)) :=
      hu_tend.add hv_tend
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun s => ?_)
    have hdecomp : (u - v) s - (u (-1) - f_low) = (u s - u (-1)) - (v s - f_low) := by
      ext x; simp [Pi.sub_apply]; abel
    rw [hdecomp]
    exact eLpNorm_sub_le (by norm_num)
  have hBv_nn : 0 ≤ 2 * (Ctr * a) := by positivity
  have hBv_le : 2 * (Ctr * a) ≤ 2 * ε_mild := by linarith
  have hdiff := difference_energy_from_neg_one hTest hu hv_flow hJ_uniq hJ_init hJ_Ioo
    hw₀_mem hw_tend hBv_nn hv_bdd
  rcases hdiff with ⟨hE_tend, hmain_t, hgrad_int_open, hgrad_le_open⟩
  have hH_nn : 0 ≤ H := setIntegral_nonneg (measurableSet_lt measurable_const
    (hu.smoothFiniteEnergy_u.contDiff_slice hm1_in_J).continuous.norm.measurable)
    fun _ _ => sq_nonneg _
  have hexp_err_le : Real.exp ((2 * (Ctr * a)) ^ 2) * energy (u (-1) - f_low) univ ≤ C₁ * H := by
    calc Real.exp ((2 * (Ctr * a)) ^ 2) * energy (u (-1) - f_low) univ
        ≤ Real.exp ((2 * ε_mild) ^ 2) * (Ctr * H) := by
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) htr.err_bound
            (energy_univ_nonneg _) (Real.exp_nonneg _)
          exact pow_le_pow_left₀ hBv_nn hBv_le 2
      _ = C₁ * H := by dsimp [C₁]; ring
  have hC₁_le_C : C₁ ≤ C := by
    calc C₁ ≤ 2 * C₁ := by linarith
      _ ≤ C := le_max_left _ _
  have h2C₁_le_C : 2 * C₁ ≤ C := le_max_left _ _
  have hw_smooth_open : smooth (u - v) univ (Ioo (-1) 0) :=
    (hu.velocity.mono (prod_mono hJ_Ioo Subset.rfl)).sub
      (hv_flow.velocity.mono (prod_mono Ioo_subset_Ioc_self Subset.rfl))
  have hC₁H_nn : 0 ≤ C₁ * H := mul_nonneg hC₁_pos.le hH_nn
  have hw_E_open : ∀ s ∈ Ioo (-1 : ℝ) 0,
      MemLp ((u - v) s) 2 volume ∧ energy ((u - v) s) univ ≤ C₁ * H := by
    intro s hs
    have hms := hmain_t s ⟨hJ_Ioo hs, Ioo_subset_Ioc_self hs⟩
    have hgrad_nn : 0 ≤ ∫ τ in Ioo (-1) s, ∫ x : Space, gradSq ((u - v) τ) x :=
      setIntegral_nonneg measurableSet_Ioo fun τ _ =>
        integral_nonneg fun x => gradSq_nonneg_split ((u - v) τ) x
    exact ⟨hms.1, by linarith [hms.2.2.2, hexp_err_le]⟩
  rcases spacetime_L10_3_le_of_energy_gradSq hC_Sob hSob_fn hw_smooth_open
    hC₁H_nn hC₁H_nn hw_E_open hgrad_int_open (hgrad_le_open.trans hexp_err_le) with
    ⟨hL10_int, hL10_eq, hL10_le⟩
  refine ⟨v, q, hv_flow, hv_small, hv_bdd, hw_tend, hE_tend, ?_, hgrad_int_open, ?_, ?_,
    hL10_int, hL10_eq, ?_⟩
  · intro t ht
    have hmt := hmain_t t ht
    refine ⟨hmt.2.1, hmt.2.2.1, ?_⟩
    calc energy ((u - v) t) univ +
          (∫ s in Ioo (-1) t, ∫ x : Space, gradSq ((u - v) s) x)
        ≤ C₁ * H := hmt.2.2.2.trans hexp_err_le
      _ ≤ C * H := mul_le_mul_of_nonneg_right hC₁_le_C hH_nn
  · calc (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq ((u - v) s) x)
        ≤ C₁ * H := hgrad_le_open.trans hexp_err_le
      _ ≤ C * H := mul_le_mul_of_nonneg_right hC₁_le_C hH_nn
  · intro t ht
    have hEt := (hw_E_open t ht).2
    have hGt : (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq ((u - v) s) x) ≤ C₁ * H :=
      hgrad_le_open.trans hexp_err_le
    calc energy ((u - v) t) univ +
          (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq ((u - v) s) x)
        ≤ 2 * C₁ * H := by linarith
      _ ≤ C * H := mul_le_mul_of_nonneg_right h2C₁_le_C hH_nn
  · calc
      _ ≤ C_Sob ^ 2 * (C₁ * H) ^ (2 / 3 : ℝ) * (C₁ * H) := hL10_le
      _ = (C_Sob ^ 2 * C₁ ^ (5 / 3 : ℝ)) * H ^ (5 / 3 : ℝ) := by
          rw [Real.mul_rpow hC₁_pos.le hH_nn]
          have hC₁_pow : C₁ ^ (2 / 3 : ℝ) * C₁ = C₁ ^ (5 / 3 : ℝ) := by
            nth_rw 2 [← Real.rpow_one C₁]
            rw [← Real.rpow_add hC₁_pos]
            norm_num
          have hH_pow : H ^ (2 / 3 : ℝ) * H = H ^ (5 / 3 : ℝ) := by
            nth_rw 2 [← Real.rpow_one H]
            rw [← Real.rpow_add' hH_nn (by norm_num)]
            norm_num
          calc C_Sob ^ 2 * (C₁ ^ (2 / 3 : ℝ) * H ^ (2 / 3 : ℝ)) * (C₁ * H)
              = C_Sob ^ 2 * (C₁ ^ (2 / 3 : ℝ) * C₁) * (H ^ (2 / 3 : ℝ) * H) := by ring
            _ = (C_Sob ^ 2 * C₁ ^ (5 / 3 : ℝ)) * H ^ (5 / 3 : ℝ) := by rw [hC₁_pow, hH_pow]
      _ ≤ C * H ^ (5 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hH_nn _)

/-- Closed-top mild splitting theorem (`J = Icc (-1) 0`), directly establishing `Epoch.lean`'s
`splitEnergy u a₀ (C * tailEnergy (u (-1)) a)` under the manuscript's threshold choice
`a ≤ a₀ / (4 * (1 + Ctr))` for sufficiently small `a₀`. -/
theorem mild_splitting_closed_splitEnergy
    (hMild : MildContraction)
    (hTest : IncompressibleEnergyTesting)
    (hSob : Sobolev3D)
    (Ctr : ℝ) (hCtr : 0 < Ctr) :
    ∃ a₀_max C : ℝ, 0 < a₀_max ∧ 0 < C ∧
      ∀ (a a₀ : ℝ) (u : Velocity) (p : Pressure) (f_low : Space → Space),
        0 < a → a₀ ≤ a₀_max → a ≤ a₀ / (4 * (1 + Ctr)) →
        ClassicalFlow u p (Icc (-1) 0) →
        SolenoidalTruncationData (u (-1)) f_low a Ctr →
        splitEnergy u a₀ (C * tailEnergy (u (-1)) a) := by
  rcases mild_splitting_general hMild hTest hSob Ctr hCtr with
    ⟨ε_mild, C_gen, hε_pos, hC_pos, hgen⟩
  refine ⟨2 * ε_mild, 2 * C_gen, by positivity, by positivity, ?_⟩
  intro a a₀ u p f_low ha ha₀_max ha_le hu htr
  have h1Ctr_pos : 0 < 1 + Ctr := by linarith
  have h4_pos : 0 < 4 * (1 + Ctr) := by positivity
  have h2Ca_le : 2 * (Ctr * a) ≤ a₀ := by
    have hmul : a * (4 * (1 + Ctr)) ≤ a₀ := (le_div_iff₀ h4_pos).mp ha_le
    nlinarith
  have hCa_le : Ctr * a ≤ ε_mild := by linarith
  rcases hgen a a₀ u p (Icc (-1) 0) f_low ha hCa_le h2Ca_le (Or.inl rfl) hu htr with
    ⟨v, _q, _hv_flow, hv_small, _hv_bdd, _hw_tend, _hE_tend, hmain_t, hgrad_int_open,
      hgrad_le_open, _hsum_open, _hL10_int, _hL10_eq, _hL10_le⟩
  let w := u - v
  -- `Ioc (-1) 0 ×ˢ univ` and `Ioo (-1) 0 ×ˢ univ` differ only inside `{0} ×ˢ univ` of measure 0
  have hae_set : (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set Space) : Set (ℝ × Space)) =ᵐ[volume]
      (Ioc (-1 : ℝ) 0 ×ˢ (univ : Set Space)) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set Space)) \
          (Ioc (-1 : ℝ) 0 ×ˢ (univ : Set Space)) = ∅ := by
        ext ⟨s, x⟩
        simp only [Set.mem_sdiff, mem_prod, mem_univ, and_true, mem_Ioo, mem_Ioc, mem_empty_iff_false,
          iff_false, not_and]
        intro hs hnot
        exact hnot hs.1 hs.2.le
      simp [hsub]
    · have hsub : (Ioc (-1 : ℝ) 0 ×ˢ (univ : Set Space)) \
          (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set Space)) ⊆ ({(0 : ℝ)} : Set ℝ) ×ˢ (univ : Set Space) := by
        rintro ⟨s, x⟩ ⟨⟨⟨hs1, hs2⟩, _⟩, hnot⟩
        refine ⟨mem_singleton_iff.mpr ?_, trivial⟩
        by_contra hne
        exact hnot ⟨⟨hs1, lt_of_le_of_ne hs2 hne⟩, trivial⟩
      refine measure_mono_null hsub ?_
      rw [Measure.volume_eq_prod ℝ Space, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hgrad_int_Ioc :
      IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioc (-1) 0 ×ˢ univ) volume :=
    hgrad_int_open.congr_set_ae hae_set.symm
  have hgrad_eq_Ioc :
      (∫ s in Ioc (-1) 0, ∫ x : Space, gradSq (w s) x) =
        ∫ s in Ioo (-1) 0, ∫ x : Space, gradSq (w s) x := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
  refine ⟨v, hv_small, hgrad_int_Ioc, fun t ht => ?_⟩
  have hmt := hmain_t t ⟨⟨ht.1.le, ht.2⟩, ht⟩
  refine ⟨hmt.1, ?_⟩
  have hgrad_t_nn : 0 ≤ ∫ s in Ioo (-1) t, ∫ x : Space, gradSq (w s) x :=
    setIntegral_nonneg measurableSet_Ioo fun s _ =>
      integral_nonneg fun x => gradSq_nonneg_split (w s) x
  rw [hgrad_eq_Ioc]
  linarith [hmt.2.2, hgrad_le_open]

/-- Open-top mild splitting theorem (`J = Ico (-1) 0`) for Section 7 (Proposition 7.1) and
Corollary 4.2: yields `u = v + w` with `‖v‖ ≤ 2 Ctr a`, initial `L²` convergence at `-1`,
energy + dissipation bound `≤ C * H` across `(-1, 0)`, and `∫∫ ‖w‖^(10/3) ≤ C * H^(5/3)`. -/
theorem mild_splitting_open_top
    (hMild : MildContraction)
    (hTest : IncompressibleEnergyTesting)
    (hSob : Sobolev3D)
    (Ctr : ℝ) (hCtr : 0 < Ctr) :
    ∃ a_max C : ℝ, 0 < a_max ∧ 0 < C ∧
      ∀ (a : ℝ) (u : Velocity) (p : Pressure) (f_low : Space → Space),
        0 < a → a ≤ a_max →
        ClassicalFlow u p (Ico (-1) 0) →
        SolenoidalTruncationData (u (-1)) f_low a Ctr →
        let H := tailEnergy (u (-1)) a
        ∃ (v : Velocity) (q : Pressure),
          ClassicalFlow v q (Ioc (-1) 0) ∧
          smallMild v (2 * (Ctr * a)) ∧
          (∀ t ∈ Ioc (-1 : ℝ) 0, ∀ x : Space, ‖v t x‖ ≤ 2 * (Ctr * a)) ∧
          Tendsto (fun s => eLpNorm ((u - v) s - (u (-1) - f_low)) 2 volume)
            (𝓝[>] (-1)) (𝓝 0) ∧
          Tendsto (fun s => energy ((u - v) s) univ)
            (𝓝[>] (-1)) (𝓝 (energy (u (-1) - f_low) univ)) ∧
          IntegrableOn (fun z : ℝ × Space => gradSq ((u - v) z.1) z.2)
            (Ioo (-1) 0 ×ˢ univ) volume ∧
          (∀ t ∈ Ioo (-1 : ℝ) 0,
            Integrable (fun x : Space => ‖(u - v) t x‖ ^ 2) volume ∧
            energy ((u - v) t) univ +
              (∫ s in Ioo (-1) 0, ∫ x : Space, gradSq ((u - v) s) x) ≤ C * H) ∧
          IntegrableOn (fun z : ℝ × Space => ‖(u - v) z.1 z.2‖ ^ (10 / 3 : ℝ))
            (Ioo (-1) 0 ×ˢ univ) volume ∧
          (∫ z in Ioo (-1) 0 ×ˢ univ, ‖(u - v) z.1 z.2‖ ^ (10 / 3 : ℝ)) ≤
            C * H ^ (5 / 3 : ℝ) ∧
          (∫ s in Ioo (-1) 0, ∫ x : Space, ‖(u - v) s x‖ ^ (10 / 3 : ℝ)) ≤
            C * H ^ (5 / 3 : ℝ) := by
  rcases mild_splitting_general hMild hTest hSob Ctr hCtr with
    ⟨ε_mild, C, hε_pos, hC_pos, hgen⟩
  refine ⟨ε_mild / Ctr, C, div_pos hε_pos hCtr, hC_pos, ?_⟩
  intro a u p f_low ha ha_max hu htr H
  have hCa_le : Ctr * a ≤ ε_mild := by
    rw [mul_comm]
    exact (le_div_iff₀ hCtr).mp ha_max
  rcases hgen a (2 * (Ctr * a)) u p (Ico (-1) 0) f_low ha hCa_le le_rfl (Or.inr rfl) hu htr with
    ⟨v, q, hv_flow, hv_small, hv_bdd, hw_tend, hE_tend, hmain_t, hgrad_int_open,
      _hgrad_le_open, hsum_open, hL10_int, hL10_eq, hL10_le⟩
  refine ⟨v, q, hv_flow, hv_small, hv_bdd, hw_tend, hE_tend, hgrad_int_open, ?_,
    hL10_int, hL10_eq.trans_le hL10_le, hL10_le⟩
  intro t ht
  exact ⟨(hmain_t t ⟨Ioo_subset_Ico_self ht, Ioo_subset_Ioc_self ht⟩).1, hsum_open t ht⟩

/-- Critical `L³` initial slice control (Section 2.1):
if `f ∈ L³(ℝ³)` and `a > 0`, then `tailEnergy f a ≤ cubeMass f univ / a`
(so `‖f‖₃ ≤ M` implies `H ≤ M³ / a`). -/
theorem tailEnergy_le_cubeMass_div_split {f : Space → Space} {a : ℝ}
    (ha : 0 < a) (hf_meas : Measurable f)
    (hf_L3 : Integrable (fun x : Space => ‖f x‖ ^ 3) volume) :
    tailEnergy f a ≤ cubeMass f univ / a := by
  have hS : MeasurableSet {x : Space | a < ‖f x‖} :=
    measurableSet_lt measurable_const hf_meas.norm
  unfold tailEnergy energy cubeMass
  rw [Measure.restrict_univ, ← integral_div, ← integral_indicator hS]
  have hdom : Integrable (fun x : Space => ‖f x‖ ^ 3 / a) volume := hf_L3.div_const a
  have hind_int : Integrable ({x : Space | a < ‖f x‖}.indicator fun x => ‖f x‖ ^ 2) volume := by
    refine hdom.mono' ((hf_meas.norm.pow_const 2).indicator hS).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : a < ‖f x‖
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), le_div_iff₀ ha]
      have : a * ‖f x‖ ^ 2 ≤ ‖f x‖ * ‖f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hx.le (sq_nonneg _)
      linarith [show ‖f x‖ * ‖f x‖ ^ 2 = ‖f x‖ ^ 3 by ring]
    · rw [indicator_of_notMem hx, norm_zero]
      exact div_nonneg (pow_nonneg (norm_nonneg _) 3) ha.le
  refine integral_mono hind_int hdom fun x => ?_
  by_cases hx : a < ‖f x‖
  · rw [indicator_of_mem hx, le_div_iff₀ ha]
    have : a * ‖f x‖ ^ 2 ≤ ‖f x‖ * ‖f x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hx.le (sq_nonneg _)
    linarith [show ‖f x‖ * ‖f x‖ ^ 2 = ‖f x‖ ^ 3 by ring]
  · rw [indicator_of_notMem hx]
    exact div_nonneg (pow_nonneg (norm_nonneg _) 3) ha.le

end CriticalFlow
