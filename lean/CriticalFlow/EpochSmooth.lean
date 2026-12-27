-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Definitions
public import CriticalFlow.Claims
public import CriticalFlow.Epoch

@[expose] public section
noncomputable section

namespace CriticalFlow.Regular

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! # Quantitative regular interval estimates, `L³(B₂(k))` stability, and initial margin

This module formalizes Section 2 of the manuscript:
* Universal standard textbook hypotheses (`Sobolev3D`, `HeatSemigroup3D`,
  `OseenPropagator3D`, `DuhamelDifference`) stated without baking in any of the
  manuscript's bootstrap, interpolation, or scaling arguments.
* Full proofs of all `Lᵖ` interpolation, product Hölder, local `L³(B₂(k))` and
  `L³(unitCube k)` restriction, and singular Beta-type time-integral estimates.
* Full proof of the continuity of the bootstrap norms and the quadratic bootstrap /
  connectedness argument yielding `(2.4)` and `(2.5)`.
* Full proof of the spatial derivative estimates `0 ≤ j ≤ 2` (and general `j`) on
  `[s + d/2, s + d]` from `(2.4)` and `InteriorEstimate`.
* Full proof of regular time selection in `[-3/4, -5/8]` from the energy bound on `w`
  (`splitEnergy`) and the initial regular interval `[start - τ, start + τ]` together with
  the time margins for `start` (`s_*`).
-/

/-! ## Operators for the mild difference equation -/

/-! ## Standard universal textbook hypotheses -/

/-- Standard 3D Gagliardo–Nirenberg–Sobolev embedding `‖f‖_{L⁶(ℝ³)} ≤ C ‖∇f‖_{L²(ℝ³)}`
for smooth `H¹(ℝ³)` vector fields. -/
def Sobolev3D : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Space → Space,
    ContDiff ℝ ∞ f →
    Integrable (fun x => ‖f x‖ ^ 2) volume →
    Integrable (fun x => gradSq f x) volume →
    MemLp f 6 volume ∧ lpNorm f 6 volume ≤ C * Real.sqrt (∫ x, gradSq f x)

/-! ## Basic geometric, smoothness, and derivative-norm lemmas -/

/-- Every half-open unit lattice cube centered at `k` lies strictly inside `B₂(k)`. -/
theorem unitCube_subset_ball_two (k : Site) : unitCube k ⊆ ball (point k) 2 := by
  intro x hx
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hcoord : ∀ i : Fin 3, ‖x i - point k i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    intro i
    have hi := hx i
    rw [Real.norm_eq_abs]
    have habs : |x i - point k i| ≤ 1 / 2 := abs_le.2 ⟨hi.1, hi.2.le⟩
    nlinarith [abs_nonneg (x i - point k i)]
  have hsum : ∑ i : Fin 3, ‖x i - point k i‖ ^ 2 ≤ 3 * (1 / 2 : ℝ) ^ 2 := by
    calc ∑ i : Fin 3, ‖x i - point k i‖ ^ 2
        ≤ ∑ _i : Fin 3, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 * (1 / 2 : ℝ) ^ 2 := by norm_num
  have hlt : √(∑ i : Fin 3, ‖(x - point k) i‖ ^ 2) < √4 := by
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
    simpa only [PiLp.sub_apply] using lt_of_le_of_lt hsum (by norm_num)
  exact hlt.trans_eq (by norm_num)

/-- Restriction of a `Solution` to smaller spatial and temporal domains preserving interiors. -/
theorem Solution.mono {u : Velocity} {p : Pressure} {Ω Ω' : Set Space} {I I' : Set ℝ}
    (hsol : Solution u p Ω I) (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I)
    (hint : interior I' ⊆ interior I) : Solution u p Ω' I' where
  velocity := hsol.velocity.mono (prod_mono hI hΩ)
  pressure := hsol.pressure.mono (prod_mono hI hΩ)
  solenoidal := fun t ht x hx => hsol.solenoidal t (hI ht) x (hΩ hx)
  momentum := fun t ht x hx => hsol.momentum t (hint ht) x (hΩ hx)

/-- Spatial smoothness at a fixed time slice of a space-time smooth field. -/
theorem contDiff_slice_of_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {I : Set ℝ} (hv : smooth v univ I) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ ∞ (v t) := by
  rw [← contDiffOn_univ]
  have hcomp : v t = Function.uncurry v ∘ fun x : Space => (t, x) := rfl
  rw [hcomp]
  exact hv.comp (by fun_prop) (fun x _ => ⟨ht, trivial⟩)

/-- Temporal smoothness at a fixed spatial point of a space-time smooth field. -/
theorem contDiffOn_time_of_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {I J' : Set ℝ} (hv : smooth v univ I) (hJ' : J' ⊆ I) (x : Space) :
    ContDiffOn ℝ ∞ (fun t => v t x) J' := by
  have hcomp : (fun t => v t x) = Function.uncurry v ∘ fun t : ℝ => (t, x) := rfl
  rw [hcomp]
  exact hv.comp (by fun_prop) (fun t ht => ⟨hJ' ht, trivial⟩)

@[simp]
theorem jet_zero_eq (u : Velocity) (t : ℝ) (x : Space) : jet u 0 t x = ‖u t x‖ := by
  simp [jet]

theorem norm_direction (i : Fin 3) : ‖direction i‖ = 1 := by
  simp [direction]

/-- The Euclidean gradient norm `√(gradSq (u t) x)` is controlled by `√3 * jet u 1 t x`. -/
theorem sqrt_gradSq_le_jet_one (u : Velocity) (t : ℝ) (x : Space) :
    Real.sqrt (gradSq (u t) x) ≤ Real.sqrt 3 * jet u 1 t x := by
  have hjet : jet u 1 t x = ‖fderiv ℝ (u t) x‖ := by
    simp [jet, norm_iteratedFDeriv_one]
  have hterm : ∀ i : Fin 3, ‖dx (u t) i x‖ ^ 2 ≤ (jet u 1 t x) ^ 2 := by
    intro i
    have h1 : ‖dx (u t) i x‖ ≤ jet u 1 t x := by
      rw [hjet, dx]
      calc ‖fderiv ℝ (u t) x (direction i)‖
          ≤ ‖fderiv ℝ (u t) x‖ * ‖direction i‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (u t) x‖ := by rw [norm_direction, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsum : gradSq (u t) x ≤ 3 * (jet u 1 t x) ^ 2 := by
    calc gradSq (u t) x = ∑ i : Fin 3, ‖dx (u t) i x‖ ^ 2 := rfl
      _ ≤ ∑ _i : Fin 3, (jet u 1 t x) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = 3 * (jet u 1 t x) ^ 2 := by norm_num
  calc Real.sqrt (gradSq (u t) x)
      ≤ Real.sqrt (3 * (jet u 1 t x) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 3 * Real.sqrt ((jet u 1 t x) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 3 * jet u 1 t x := by
        rw [Real.sqrt_sq (by unfold jet; positivity)]

/-- For a continuous field in `L^∞(ℝ³)`, the essential supremum bound holds everywhere. -/
theorem norm_le_lpNorm_top_of_continuous {g : Space → Space}
    (hcont : Continuous g) (hg : MemLp g ∞ volume) (x : Space) :
    ‖g x‖ ≤ lpNorm g ∞ volume := by
  by_contra hgt
  replace hgt : lpNorm g ∞ volume < ‖g x‖ := lt_of_not_ge hgt
  have hopen : IsOpen {y : Space | lpNorm g ∞ volume < ‖g y‖} :=
    isOpen_lt continuous_const hcont.norm
  have hpos : 0 < volume {y : Space | lpNorm g ∞ volume < ‖g y‖} :=
    hopen.measure_pos volume ⟨x, hgt⟩
  have hae : ∀ᵐ y ∂(volume : Measure Space), ‖g y‖ ≤ lpNorm g ∞ volume :=
    ae_le_lpNorm_exponent_top hg
  have hzero : volume {y : Space | lpNorm g ∞ volume < ‖g y‖} = 0 := by
    rw [ae_iff] at hae
    convert hae using 2
    ext y
    simp
  exact hpos.ne' hzero

/-! ## `Lᵖ` membership, Hölder product bounds, interpolation, and ball restriction -/

/-- Square-integrability of `‖f ·‖²` for an a.e. strongly measurable field gives `MemLp f 2`
and identifies `lpNorm f 2 volume` with `√(energy f univ)`. -/
theorem memLp_two_of_integrable_sq {f : Space → Space}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun x => ‖f x‖ ^ 2) volume) :
    MemLp f 2 volume ∧ lpNorm f 2 volume = Real.sqrt (energy f univ) := by
  have hmem : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq_norm hf_meas).2 hf_int
  refine ⟨hmem, ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf_meas]
  simp only [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
  unfold energy
  rw [Measure.restrict_univ]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  norm_cast

/-- Uniform pointwise bound gives `MemLp f ∞` and `lpNorm f ∞ ≤ B`. -/
theorem memLp_top_of_bdd {f : Space → Space} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hB : 0 ≤ B)
    (hf_bdd : ∀ x : Space, ‖f x‖ ≤ B) :
    MemLp f ∞ volume ∧ lpNorm f ∞ volume ≤ B := by
  have hmem : MemLp f ∞ volume := memLp_top_of_bound hf_meas B (ae_of_all _ hf_bdd)
  refine ⟨hmem, ?_⟩
  rw [← toReal_eLpNorm]
  have hle : eLpNorm f ∞ volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hf_meas]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hf_bdd)
  exact ENNReal.toReal_le_of_le_ofReal hB hle

/-- `L² ∩ L^∞ → L⁶` bound: if `f ∈ L²(ℝ³)` and `‖f x‖ ≤ B` everywhere (`B ≥ 0`), then
`f ∈ L⁶(ℝ³)` and `‖f‖₆ ≤ B^{2/3} ‖f‖₂^{1/3}`. -/
theorem memLp_six_of_two_bdd {f : Space → Space} {B : ℝ}
    (hf2 : MemLp f 2 volume) (hB : 0 ≤ B) (hf_bdd : ∀ x : Space, ‖f x‖ ≤ B) :
    MemLp f 6 volume ∧
      lpNorm f 6 volume ≤ B ^ (2 / 3 : ℝ) * (lpNorm f 2 volume) ^ (1 / 3 : ℝ) := by
  have hmeas := hf2.aestronglyMeasurable
  have hlin : ∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂volume ≤
      (ENNReal.ofReal B) ^ (4 : ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun x => ?_
    have hxB : ‖f x‖ₑ ≤ ENNReal.ofReal B := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hf_bdd x)
    have hsplit : ‖f x‖ₑ ^ (6 : ℝ) = ‖f x‖ₑ ^ (4 : ℝ) * ‖f x‖ₑ ^ (2 : ℝ) := by
      rw [show (6 : ℝ) = (4 : ℝ) + (2 : ℝ) by norm_num]
      exact ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) 4 2 (by norm_num) (by norm_num)
    rw [hsplit]
    gcongr
  have he2 : eLpNorm f 2 volume = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
    simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by simp) hmeas
  have he6 : eLpNorm f 6 volume = (∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂volume) ^ (1 / 6 : ℝ) := by
    simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 6) (by norm_num) (by simp) hmeas
  have hsq_eq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
    rw [he2, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have he6_le : eLpNorm f 6 volume ≤
      (ENNReal.ofReal B) ^ (2 / 3 : ℝ) * (eLpNorm f 2 volume) ^ (1 / 3 : ℝ) := by
    rw [he6]
    calc (∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂volume) ^ (1 / 6 : ℝ)
        ≤ ((ENNReal.ofReal B) ^ (4 : ℝ) * (eLpNorm f 2 volume) ^ (2 : ℝ)) ^ (1 / 6 : ℝ) := by
          rw [← hsq_eq]
          gcongr
      _ = ((ENNReal.ofReal B) ^ (4 : ℝ)) ^ (1 / 6 : ℝ) *
            ((eLpNorm f 2 volume) ^ (2 : ℝ)) ^ (1 / 6 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = (ENNReal.ofReal B) ^ (2 / 3 : ℝ) * (eLpNorm f 2 volume) ^ (1 / 3 : ℝ) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num
  have hlt_top : eLpNorm f 6 volume < ⊤ := by
    refine lt_of_le_of_lt he6_le (ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.eLpNorm_ne_top
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 hlt_top, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have hne1 : (ENNReal.ofReal B) ^ (2 / 3 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
  have hne2 : (eLpNorm f 2 volume) ^ (1 / 3 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.eLpNorm_ne_top).ne
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) he6_le
  simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hB] using htr

/-- `L²`–`L⁶` interpolation to `L³` on `ℝ³`: `‖f‖₃ ≤ ‖f‖₂^{1/2} ‖f‖₆^{1/2}`. -/
theorem interp_L2_L6_to_L3 {f : Space → Space}
    (hf2 : MemLp f 2 volume) (hf6 : MemLp f 6 volume) :
    MemLp f 3 volume ∧
      lpNorm f 3 volume ≤
        (lpNorm f 2 volume) ^ (1 / 2 : ℝ) * (lpNorm f 6 volume) ^ (1 / 2 : ℝ) := by
  have hmeas := hf2.aestronglyMeasurable
  let g : Space → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ (3 / 2 : ℝ)
  have hg_meas : AEMeasurable g volume :=
    (ENNReal.continuous_rpow_const.measurable).comp_aemeasurable hmeas.eNorm
  have hpqr : Real.HolderTriple (4 / 3 : ℝ) (4 : ℝ) (1 : ℝ) :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  have hhold := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hpqr volume hg_meas hg_meas
  have hmul_eq : ∫⁻ x, (g * g) x ^ (1 : ℝ) ∂volume = ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂volume := by
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, g, ENNReal.rpow_one]
    have h1 := (ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) (3 / 2) (3 / 2)
      (by norm_num) (by norm_num)).symm
    simpa [show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num] using h1
  have hq_eq : ∫⁻ x, g x ^ (4 / 3 : ℝ) ∂volume = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
    have he2 : eLpNorm f 2 volume = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
      simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by simp) hmeas
    rw [he2, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    dsimp only [g]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hr_eq : ∫⁻ x, g x ^ (4 : ℝ) ∂volume = (eLpNorm f 6 volume) ^ (6 : ℝ) := by
    have he6 : eLpNorm f 6 volume = (∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂volume) ^ (1 / 6 : ℝ) := by
      simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 6) (by norm_num) (by simp) hmeas
    rw [he6, ← ENNReal.rpow_mul, show (1 / 6 : ℝ) * 6 = 1 by norm_num, ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    dsimp only [g]
    rw [← ENNReal.rpow_mul]
    norm_num
  have he3 : eLpNorm f 3 volume = (∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂volume) ^ (1 / 3 : ℝ) := by
    simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 3) (by norm_num) (by simp) hmeas
  have he3_le : eLpNorm f 3 volume ≤
      (eLpNorm f 2 volume) ^ (1 / 2 : ℝ) * (eLpNorm f 6 volume) ^ (1 / 2 : ℝ) := by
    rw [he3]
    have h1 : ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂volume ≤
        (eLpNorm f 2 volume) ^ (3 / 2 : ℝ) * (eLpNorm f 6 volume) ^ (3 / 2 : ℝ) := by
      have hh := hhold
      rw [hmul_eq, hq_eq, hr_eq, one_div_one, ENNReal.rpow_one,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hh
      convert hh using 2 <;> norm_num
    calc (∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂volume) ^ (1 / 3 : ℝ)
        ≤ ((eLpNorm f 2 volume) ^ (3 / 2 : ℝ) *
            (eLpNorm f 6 volume) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) := by gcongr
      _ = ((eLpNorm f 2 volume) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) *
            ((eLpNorm f 6 volume) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = (eLpNorm f 2 volume) ^ (1 / 2 : ℝ) * (eLpNorm f 6 volume) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num
  have hne1 : (eLpNorm f 2 volume) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.eLpNorm_ne_top).ne
  have hne2 : (eLpNorm f 6 volume) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf6.eLpNorm_ne_top).ne
  have hlt_top : eLpNorm f 3 volume < ⊤ :=
    lt_of_le_of_lt he3_le (ENNReal.mul_lt_top hne1.lt_top hne2.lt_top)
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 hlt_top, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) he3_le
  simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using htr

/-- Local `L⁶(ℝ³) → L³(B₂(k))` Hölder bound on any ball of radius `2`. -/
theorem restrict_L6_to_L3_ball {f : Space → Space} (hf6 : MemLp f 6 volume) (k : Site) :
    MemLp f 3 (volume.restrict (ball (point k) 2)) ∧
      lpNorm f 3 (volume.restrict (ball (point k) 2)) ≤
        (volume.real (ball (0 : Space) 2)) ^ (1 / 6 : ℝ) * lpNorm f 6 volume := by
  let μk := volume.restrict (ball (point k) 2)
  have hf6_loc : MemLp f 6 μk := hf6.restrict (ball (point k) 2)
  have hvol_eq : volume (ball (point k) 2) = volume (ball (0 : Space) 2) := by
    rw [Measure.addHaar_ball_center (volume : Measure Space) (point k) 2,
      Measure.addHaar_ball_center (volume : Measure Space) (0 : Space) 2]
  have hμk_univ : μk univ = volume (ball (0 : Space) 2) := by
    rw [Measure.restrict_apply_univ, hvol_eq]
  have hvol_lt : volume (ball (0 : Space) 2) < ⊤ := measure_ball_lt_top
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 3) (q := 6) (by norm_num) hf6_loc.aestronglyMeasurable
  have hexp : (1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) = (1 / 6 : ℝ) := by norm_num
  rw [hexp, hμk_univ] at hcmp
  have he6_mono : eLpNorm f 6 μk ≤ eLpNorm f 6 volume :=
    eLpNorm_mono_measure f Measure.restrict_le_self
  have he3_le : eLpNorm f 3 μk ≤
      eLpNorm f 6 volume * (volume (ball (0 : Space) 2)) ^ (1 / 6 : ℝ) :=
    hcmp.trans (by gcongr)
  have hrpow_ne : (volume (ball (0 : Space) 2)) ^ (1 / 6 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hvol_lt.ne).ne
  have hlt_top : eLpNorm f 3 μk < ⊤ :=
    lt_of_le_of_lt he3_le (ENNReal.mul_lt_top hf6.eLpNorm_ne_top.lt_top hrpow_ne.lt_top)
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 hlt_top, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hf6.eLpNorm_ne_top hrpow_ne) he3_le
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm] at htr
  exact htr

/-- Restriction of global `L³(ℝ³)` to `L³(B₂(k))`. -/
theorem restrict_L3_ball {f : Space → Space} (hf3 : MemLp f 3 volume) (k : Site) :
    MemLp f 3 (volume.restrict (ball (point k) 2)) ∧
      lpNorm f 3 (volume.restrict (ball (point k) 2)) ≤ lpNorm f 3 volume := by
  refine ⟨hf3.restrict _, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf3.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- Restriction from `L³(B₂(k))` to `L³(unitCube k)`. -/
theorem restrict_L3_unitCube_of_ball {f : Space → Space} {k : Site}
    (hf : MemLp f 3 (volume.restrict (ball (point k) 2))) :
    MemLp f 3 (volume.restrict (unitCube k)) ∧
      lpNorm f 3 (volume.restrict (unitCube k)) ≤
        lpNorm f 3 (volume.restrict (ball (point k) 2)) := by
  have hle : volume.restrict (unitCube k) ≤ volume.restrict (ball (point k) 2) :=
    Measure.restrict_mono (unitCube_subset_ball_two k) le_rfl
  have he : eLpNorm f 3 (volume.restrict (unitCube k)) ≤
      eLpNorm f 3 (volume.restrict (ball (point k) 2)) :=
    eLpNorm_mono_measure f hle
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    (lt_of_le_of_lt he hf.eLpNorm_ne_top.lt_top), ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top he

/-- Converting `MemLp g 3 (volume.restrict S)` into `IntegrableOn` of `‖g x‖³` and `cubeMass`. -/
theorem integrableOn_cube_of_memLp_three {g : Space → Space} {S : Set Space}
    (hg : MemLp g 3 (volume.restrict S)) :
    IntegrableOn (fun x => ‖g x‖ ^ 3) S volume ∧
      cubeMass g S = (lpNorm g 3 (volume.restrict S)) ^ 3 := by
  have hint : IntegrableOn (fun x => ‖g x‖ ^ 3) S volume := by
    have h1 := hg.integrable_norm_rpow (by norm_num) (by simp)
    simpa only [IntegrableOn, Real.rpow_ofNat, ENNReal.toReal_ofNat] using h1
  refine ⟨hint, ?_⟩
  have hlp := lpNorm_eq_integral_norm_rpow_toReal
    (p := 3) (by norm_num) (by simp) hg.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat] at hlp
  have hnonneg : 0 ≤ ∫ x in S, ‖g x‖ ^ (3 : ℝ) :=
    setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => by positivity)
  rw [hlp, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnonneg,
    show (3⁻¹ : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  unfold cubeMass
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  norm_cast

/-- Pointwise norm product bound in `L⁶ × L⁶ → L³`. -/
theorem memLp_mul_L6_L6 {F G : Space → Space}
    (hF : MemLp F 6 volume) (hG : MemLp G 6 volume) :
    MemLp (fun x => ‖F x‖ * ‖G x‖) 3 volume ∧
      lpNorm (fun x => ‖F x‖ * ‖G x‖) 3 volume ≤ lpNorm F 6 volume * lpNorm G 6 volume := by
  have htriple_eq : (6 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp)]
    simp only [ENNReal.toReal_add (by simp : (6 : ℝ≥0∞)⁻¹ ≠ ⊤) (by simp : (6 : ℝ≥0∞)⁻¹ ≠ ⊤),
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have inst : ENNReal.HolderTriple 6 6 3 := ⟨htriple_eq⟩
  have hmem : MemLp (fun x => ‖F x‖ * ‖G x‖) 3 volume := hF.norm.mul hG.norm
  refine ⟨hmem, ?_⟩
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 6) (q := 6) (r := 3)
    (fun a b : Space => ‖a‖ * ‖b‖) 1 (by fun_prop)
    hF.aestronglyMeasurable hG.aestronglyMeasurable
    (ae_of_all _ fun x => by simp)
  simp only [ENNReal.coe_one, one_mul] at hle
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top) hle

/-- Pointwise norm product bound in `L⁶ × L^∞ → L⁶`. -/
theorem memLp_mul_L6_Ltop {F G : Space → Space}
    (hF : MemLp F 6 volume) (hG : MemLp G ∞ volume) :
    MemLp (fun x => ‖F x‖ * ‖G x‖) 6 volume ∧
      lpNorm (fun x => ‖F x‖ * ‖G x‖) 6 volume ≤ lpNorm F 6 volume * lpNorm G ∞ volume := by
  have inst : ENNReal.HolderTriple 6 ∞ 6 := ⟨by simp⟩
  have hmem : MemLp (fun x => ‖F x‖ * ‖G x‖) 6 volume := hF.norm.mul hG.norm
  refine ⟨hmem, ?_⟩
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_top (f := F) (g := G) (p := 6)
    (fun a b : Space => ‖a‖ * ‖b‖) 1 (by fun_prop)
    hG.aestronglyMeasurable
    (ae_of_all _ fun x => by simp)
  simp only [ENNReal.coe_one, one_mul] at hle
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top) hle

/-- Pointwise norm product bound in `L^∞ × L⁶ → L⁶`. -/
theorem memLp_mul_Ltop_L6 {F G : Space → Space}
    (hF : MemLp F ∞ volume) (hG : MemLp G 6 volume) :
    MemLp (fun x => ‖F x‖ * ‖G x‖) 6 volume ∧
      lpNorm (fun x => ‖F x‖ * ‖G x‖) 6 volume ≤ lpNorm F ∞ volume * lpNorm G 6 volume := by
  have h := memLp_mul_L6_Ltop hG hF
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm] using h.1
  · simpa only [mul_comm] using h.2

/-- Pointwise norm product bound in `L^∞ × L^∞ → L^∞`. -/
theorem memLp_mul_Ltop_Ltop {F G : Space → Space}
    (hF : MemLp F ∞ volume) (hG : MemLp G ∞ volume) :
    MemLp (fun x => ‖F x‖ * ‖G x‖) ∞ volume ∧
      lpNorm (fun x => ‖F x‖ * ‖G x‖) ∞ volume ≤ lpNorm F ∞ volume * lpNorm G ∞ volume := by
  have inst : ENNReal.HolderTriple ∞ ∞ ∞ := ⟨by simp⟩
  have hmem : MemLp (fun x => ‖F x‖ * ‖G x‖) ∞ volume := hF.norm.mul hG.norm
  refine ⟨hmem, ?_⟩
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_top (f := F) (g := G) (p := ∞)
    (fun a b : Space => ‖a‖ * ‖b‖) 1 (by fun_prop)
    hG.aestronglyMeasurable
    (ae_of_all _ fun x => by simp)
  simp only [ENNReal.coe_one, one_mul] at hle
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top) hle

/-! ## Singular time integrals on `(0, h)` -/

/-- Integrability and value of `∫_0^d σ^r dσ` on `Ioo 0 d` for `r > -1` and `d > 0`. -/
theorem integrableOn_rpow_Ioo {d r : ℝ} (hd : 0 < d) (hr : -1 < r) :
    IntegrableOn (fun σ : ℝ => σ ^ r) (Ioo 0 d) volume ∧
      (∫ σ in Ioo 0 d, σ ^ r) = d ^ (r + 1) / (r + 1) := by
  have hint_iv : IntervalIntegrable (fun σ : ℝ => σ ^ r) volume 0 d :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hint : IntegrableOn (fun σ : ℝ => σ ^ r) (Ioo 0 d) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).1 hint_iv
  refine ⟨hint, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

/-- Integrability and value of `∫_{d₁}^{d₂} (d₂ - σ)^r dσ` on `Ioo d₁ d₂` for `r > -1`. -/
theorem integrableOn_sub_rpow_Ioo {d₁ d₂ r : ℝ} (hd : d₁ < d₂) (hr : -1 < r) :
    IntegrableOn (fun σ : ℝ => (d₂ - σ) ^ r) (Ioo d₁ d₂) volume ∧
      (∫ σ in Ioo d₁ d₂, (d₂ - σ) ^ r) = (d₂ - d₁) ^ (r + 1) / (r + 1) := by
  have hint_base : IntervalIntegrable (fun u : ℝ => u ^ r) volume (d₂ - d₁) (d₂ - d₂) :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hint_iv : IntervalIntegrable (fun σ : ℝ => (d₂ - σ) ^ r) volume d₁ d₂ := by
    simpa [sub_sub_cancel] using hint_base.comp_sub_left (c := d₂)
  have hint : IntegrableOn (fun σ : ℝ => (d₂ - σ) ^ r) (Ioo d₁ d₂) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).1 hint_iv
  refine ⟨hint, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ r) d₂, sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

/-- `∫_0^h (h - σ)^{-3/4} dσ = 4 h^{1/4}` for `h > 0`. -/
theorem singular_integral_three_fourths {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun σ : ℝ => (h - σ) ^ (-(3 / 4 : ℝ))) (Ioo 0 h) volume ∧
      (∫ σ in Ioo 0 h, (h - σ) ^ (-(3 / 4 : ℝ))) = 4 * h ^ (1 / 4 : ℝ) := by
  obtain ⟨hint, hval⟩ := integrableOn_sub_rpow_Ioo
    (d₁ := 0) (d₂ := h) (r := -(3 / 4 : ℝ)) hh (by norm_num)
  refine ⟨hint, ?_⟩
  rw [hval, sub_zero, show (-(3 / 4 : ℝ) + 1) = (1 / 4 : ℝ) by norm_num]
  ring

/-- `∫_0^h (h - σ)^{-1/2} dσ = 2 h^{1/2}` for `h > 0`. -/
theorem singular_integral_half {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun σ : ℝ => (h - σ) ^ (-(1 / 2 : ℝ))) (Ioo 0 h) volume ∧
      (∫ σ in Ioo 0 h, (h - σ) ^ (-(1 / 2 : ℝ))) = 2 * h ^ (1 / 2 : ℝ) := by
  obtain ⟨hint, hval⟩ := integrableOn_sub_rpow_Ioo
    (d₁ := 0) (d₂ := h) (r := -(1 / 2 : ℝ)) hh (by norm_num)
  refine ⟨hint, ?_⟩
  rw [hval, sub_zero, show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num]
  ring

/-- General two-endpoint Beta-type singular integral bound on `(0, h)` by splitting at `h / 2`. -/
theorem singular_integral_beta_split {h a b : ℝ} (hh : 0 < h)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IntegrableOn (fun σ : ℝ => (h - σ) ^ (-a) * σ ^ (-b)) (Ioo 0 h) volume ∧
      (∫ σ in Ioo 0 h, (h - σ) ^ (-a) * σ ^ (-b)) ≤
        (1 / (1 - b) + 1 / (1 - a)) * (h / 2) ^ (1 - a - b) := by
  have hh2 : 0 < h / 2 := half_pos hh
  have hh2_lt : h / 2 < h := half_lt_self hh
  obtain ⟨hintL_base, hvalL_base⟩ :=
    integrableOn_rpow_Ioo (d := h / 2) (r := -b) hh2 (by linarith)
  have hcontL1 : ContinuousOn (fun σ : ℝ => (h - σ) ^ (-a)) (Ioo 0 (h / 2)) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun σ hσ =>
      Or.inl (by linarith [hσ.2])
  have hcontL2 : ContinuousOn (fun σ : ℝ => σ ^ (-b)) (Ioo 0 (h / 2)) :=
    ContinuousOn.rpow_const continuousOn_id fun σ hσ => Or.inl hσ.1.ne'
  have hbddL : ∀ σ ∈ Ioo 0 (h / 2), (h - σ) ^ (-a) ≤ (h / 2) ^ (-a) := by
    intro σ hσ
    exact Real.rpow_le_rpow_of_nonpos hh2 (by linarith [hσ.2]) (neg_nonpos.2 ha0)
  have hintL : IntegrableOn (fun σ : ℝ => (h - σ) ^ (-a) * σ ^ (-b)) (Ioo 0 (h / 2)) volume := by
    refine (hintL_base.const_mul ((h / 2) ^ (-a))).mono'
      ((hcontL1.mul hcontL2).aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hσ.2]) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hσ.1.le _)]
    exact mul_le_mul_of_nonneg_right (hbddL σ hσ) (Real.rpow_nonneg hσ.1.le _)
  obtain ⟨hintR_base, hvalR_base⟩ :=
    integrableOn_sub_rpow_Ioo (d₁ := h / 2) (d₂ := h) (r := -a) hh2_lt (by linarith)
  have hcontR1 : ContinuousOn (fun σ : ℝ => (h - σ) ^ (-a)) (Ioo (h / 2) h) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun σ hσ =>
      Or.inl (sub_pos.2 hσ.2).ne'
  have hcontR2 : ContinuousOn (fun σ : ℝ => σ ^ (-b)) (Ioo (h / 2) h) :=
    ContinuousOn.rpow_const continuousOn_id fun σ hσ => Or.inl (lt_trans hh2 hσ.1).ne'
  have hbddR : ∀ σ ∈ Ioo (h / 2) h, σ ^ (-b) ≤ (h / 2) ^ (-b) := by
    intro σ hσ
    exact Real.rpow_le_rpow_of_nonpos hh2 hσ.1.le (neg_nonpos.2 hb0)
  have hintR : IntegrableOn (fun σ : ℝ => (h - σ) ^ (-a) * σ ^ (-b)) (Ioo (h / 2) h) volume := by
    refine (hintR_base.mul_const ((h / 2) ^ (-b))).mono'
      ((hcontR1.mul hcontR2).aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.2 hσ.2).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (lt_trans hh2 hσ.1).le _)]
    exact mul_le_mul_of_nonneg_left (hbddR σ hσ) (Real.rpow_nonneg (sub_pos.2 hσ.2).le _)
  have hintL_Ioc : IntegrableOn (fun σ : ℝ => (h - σ) ^ (-a) * σ ^ (-b))
      (Ioc 0 (h / 2)) volume :=
    hintL.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hunion : Ioc 0 (h / 2) ∪ Ioo (h / 2) h = Ioo 0 h :=
    Ioc_union_Ioo_eq_Ioo hh2.le hh2_lt
  have hdisj : Disjoint (Ioc 0 (h / 2)) (Ioo (h / 2) h) :=
    Set.disjoint_left.2 fun x hx1 hx2 => lt_irrefl (h / 2) (lt_of_lt_of_le hx2.1 hx1.2)
  have hint_all : IntegrableOn (fun σ : ℝ => (h - σ) ^ (-a) * σ ^ (-b)) (Ioo 0 h) volume := by
    rw [← hunion]
    exact hintL_Ioc.union hintR
  refine ⟨hint_all, ?_⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioo hintL_Ioc hintR,
    integral_Ioc_eq_integral_Ioo]
  have hleL : (∫ σ in Ioo 0 (h / 2), (h - σ) ^ (-a) * σ ^ (-b)) ≤
      (1 / (1 - b)) * (h / 2) ^ (1 - a - b) := by
    calc (∫ σ in Ioo 0 (h / 2), (h - σ) ^ (-a) * σ ^ (-b))
        ≤ ∫ σ in Ioo 0 (h / 2), (h / 2) ^ (-a) * σ ^ (-b) :=
          setIntegral_mono_on hintL (hintL_base.const_mul _) measurableSet_Ioo fun σ hσ =>
            mul_le_mul_of_nonneg_right (hbddL σ hσ) (Real.rpow_nonneg hσ.1.le _)
      _ = (h / 2) ^ (-a) * ∫ σ in Ioo 0 (h / 2), σ ^ (-b) := integral_const_mul _ _
      _ = (h / 2) ^ (-a) * ((h / 2) ^ (-b + 1) / (-b + 1)) := by rw [hvalL_base]
      _ = (1 / (1 - b)) * ((h / 2) ^ (-a) * (h / 2) ^ (-b + 1)) := by ring
      _ = (1 / (1 - b)) * (h / 2) ^ (1 - a - b) := by
          rw [← Real.rpow_add hh2]
          ring_nf
  have hleR : (∫ σ in Ioo (h / 2) h, (h - σ) ^ (-a) * σ ^ (-b)) ≤
      (1 / (1 - a)) * (h / 2) ^ (1 - a - b) := by
    calc (∫ σ in Ioo (h / 2) h, (h - σ) ^ (-a) * σ ^ (-b))
        ≤ ∫ σ in Ioo (h / 2) h, (h - σ) ^ (-a) * (h / 2) ^ (-b) :=
          setIntegral_mono_on hintR (hintR_base.mul_const _) measurableSet_Ioo fun σ hσ =>
            mul_le_mul_of_nonneg_left (hbddR σ hσ) (Real.rpow_nonneg (sub_pos.2 hσ.2).le _)
      _ = (∫ σ in Ioo (h / 2) h, (h - σ) ^ (-a)) * (h / 2) ^ (-b) := integral_mul_const _ _
      _ = ((h - h / 2) ^ (-a + 1) / (-a + 1)) * (h / 2) ^ (-b) := by rw [hvalR_base]
      _ = (1 / (1 - a)) * ((h / 2) ^ (-a + 1) * (h / 2) ^ (-b)) := by
          rw [show h - h / 2 = h / 2 by ring]
          ring
      _ = (1 / (1 - a)) * (h / 2) ^ (1 - a - b) := by
          rw [← Real.rpow_add hh2]
          ring_nf
  linarith

/-- `∫_0^h (h - σ)^{-3/4} σ^{-1/4} dσ ≤ 8` for `h > 0`. -/
theorem singular_integral_beta_const {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun σ : ℝ => (h - σ) ^ (-(3 / 4 : ℝ)) * σ ^ (-(1 / 4 : ℝ))) (Ioo 0 h) volume ∧
      (∫ σ in Ioo 0 h, (h - σ) ^ (-(3 / 4 : ℝ)) * σ ^ (-(1 / 4 : ℝ))) ≤ 8 := by
  obtain ⟨hint, hle⟩ := singular_integral_beta_split (h := h) (a := 3 / 4) (b := 1 / 4)
    hh (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by simpa using hint, ?_⟩
  have h1 : (1 - (3 / 4 : ℝ) - (1 / 4 : ℝ)) = 0 := by norm_num
  rw [h1, Real.rpow_zero, mul_one] at hle
  have hle' : (∫ σ in Ioo 0 h, (h - σ) ^ (-(3 / 4 : ℝ)) * σ ^ (-(1 / 4 : ℝ))) ≤
      1 / (1 - (1 / 4 : ℝ)) + 1 / (1 - (3 / 4 : ℝ)) := by simpa using hle
  linarith

/-- `∫_0^h (h - σ)^{-1/2} σ^{-1/4} dσ ≤ 4 h^{1/4}` for `h > 0`. -/
theorem singular_integral_beta_fourth {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun σ : ℝ => (h - σ) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 4 : ℝ))) (Ioo 0 h) volume ∧
      (∫ σ in Ioo 0 h, (h - σ) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 4 : ℝ))) ≤
        4 * h ^ (1 / 4 : ℝ) := by
  obtain ⟨hint, hle⟩ := singular_integral_beta_split (h := h) (a := 1 / 2) (b := 1 / 4)
    hh (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by simpa using hint, ?_⟩
  have h1 : (1 - (1 / 2 : ℝ) - (1 / 4 : ℝ)) = (1 / 4 : ℝ) := by norm_num
  have h2 : (1 / (1 - (1 / 4 : ℝ)) + 1 / (1 - (1 / 2 : ℝ))) = (10 / 3 : ℝ) := by norm_num
  rw [h1, h2] at hle
  have hh_mono : (h / 2) ^ (1 / 4 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hle' : (∫ σ in Ioo 0 h, (h - σ) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 4 : ℝ))) ≤
      (10 / 3 : ℝ) * (h / 2) ^ (1 / 4 : ℝ) := by simpa using hle
  nlinarith [Real.rpow_nonneg hh.le (1 / 4 : ℝ)]

/-! ## Time continuity of the bootstrap norms and quadratic continuity argument -/

/-- From finite kinetic energy of `w = u - v` and qualitative interior boundedness of `u` and
the time derivatives of `u, v` on `[t₁, t₂] ⊆ (-1, 0] ∩ J`, `w(t) ∈ L⁶(ℝ³) ∩ L^∞(ℝ³)` for all
`t ∈ [t₁, t₂]` and both `t ↦ ‖w(t)‖_{L⁶}` and `t ↦ ‖w(t)‖_{L^∞}` are continuous on `[t₁, t₂]`. -/
theorem continuousOn_lpNorm_six_and_top {u v : Velocity} {J : Set ℝ} {a₀ M t₁ t₂ B : ℝ}
    (hu_sm : smooth u univ J) (hv_sm : smooth v univ (Ioc (-1) 0))
    (ha₀ : 0 ≤ a₀) (hv_bdd : ∀ t ∈ Ioc (-1 : ℝ) 0, ∀ x, ‖v t x‖ ≤ a₀)
    (_hM : 0 ≤ M)
    (hw_en : ∀ t ∈ Ioc (-1 : ℝ) 0 ∩ J,
      Integrable (fun x => ‖(u - v) t x‖ ^ 2) volume ∧ energy ((u - v) t) univ ≤ M)
    (hsub : Icc t₁ t₂ ⊆ Ioc (-1) 0 ∩ J)
    (hB : 0 ≤ B)
    (hu_bdd : ∀ t ∈ Icc t₁ t₂, ∀ x : Space, ‖u t x‖ ≤ B)
    (hderiv : t₁ < t₂ → ∀ t ∈ Icc t₁ t₂, ∀ x : Space,
      ‖derivWithin (fun τ => u τ x) (Icc t₁ t₂) t‖ ≤ B ∧
      ‖derivWithin (fun τ => v τ x) (Icc t₁ t₂) t‖ ≤ B) :
    let w := u - v
    (∀ t ∈ Icc t₁ t₂, MemLp (w t) 2 volume ∧ MemLp (w t) 6 volume ∧ MemLp (w t) ∞ volume) ∧
    ContinuousOn (fun t => lpNorm (w t) 6 volume) (Icc t₁ t₂) ∧
    ContinuousOn (fun t => lpNorm (w t) ∞ volume) (Icc t₁ t₂) := by
  intro w
  have hw_cont : ∀ t ∈ Icc t₁ t₂, Continuous (w t) := by
    intro t ht
    have htu : ContDiff ℝ ∞ (u t) := contDiff_slice_of_smooth hu_sm (hsub ht).2
    have htv : ContDiff ℝ ∞ (v t) := contDiff_slice_of_smooth hv_sm (hsub ht).1
    exact htu.continuous.sub htv.continuous
  have hw_mem : ∀ t ∈ Icc t₁ t₂,
      MemLp (w t) 2 volume ∧ lpNorm (w t) 2 volume ≤ Real.sqrt M ∧
      MemLp (w t) 6 volume ∧ MemLp (w t) ∞ volume := by
    intro t ht
    have hmeas : AEStronglyMeasurable (w t) volume := (hw_cont t ht).aestronglyMeasurable
    obtain ⟨hint2, hen⟩ := hw_en t (hsub ht)
    obtain ⟨hm2, hlp2⟩ := memLp_two_of_integrable_sq hmeas hint2
    have hlp2_le : lpNorm (w t) 2 volume ≤ Real.sqrt M := by
      rw [hlp2]
      exact Real.sqrt_le_sqrt hen
    have hpt : ∀ x : Space, ‖w t x‖ ≤ B + a₀ := fun x =>
      (norm_sub_le (u t x) (v t x)).trans (add_le_add (hu_bdd t ht x) (hv_bdd t (hsub ht).1 x))
    obtain ⟨hmtop, _⟩ := memLp_top_of_bdd hmeas (by positivity) hpt
    obtain ⟨hm6, _⟩ := memLp_six_of_two_bdd hm2 (by positivity) hpt
    exact ⟨hm2, hlp2_le, hm6, hmtop⟩
  have hw_lip : ∀ τ₁ ∈ Icc t₁ t₂, ∀ τ₂ ∈ Icc t₁ t₂, ∀ x : Space,
      ‖w τ₂ x - w τ₁ x‖ ≤ 2 * B * |τ₂ - τ₁| := by
    intro τ₁ hτ₁ τ₂ hτ₂ x
    rcases eq_or_lt_of_le (hτ₁.1.trans hτ₁.2) with h_eq | h_lt
    · have h1 : τ₁ = t₁ := le_antisymm (hτ₁.2.trans h_eq.symm.le) hτ₁.1
      have h2 : τ₂ = t₁ := le_antisymm (hτ₂.2.trans h_eq.symm.le) hτ₂.1
      subst h1 h2
      simp
    · have hu_diff : DifferentiableOn ℝ (fun τ => u τ x) (Icc t₁ t₂) :=
        (contDiffOn_time_of_smooth hu_sm (fun t ht => (hsub ht).2) x).differentiableOn (by simp)
      have hv_diff : DifferentiableOn ℝ (fun τ => v τ x) (Icc t₁ t₂) :=
        (contDiffOn_time_of_smooth hv_sm (fun t ht => (hsub ht).1) x).differentiableOn (by simp)
      have hu_mv := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_derivWithin_le hu_diff
        (fun t ht => (hderiv h_lt t ht x).1) hτ₁ hτ₂
      have hv_mv := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_derivWithin_le hv_diff
        (fun t ht => (hderiv h_lt t ht x).2) hτ₁ hτ₂
      rw [Real.norm_eq_abs] at hu_mv hv_mv
      have hrew : w τ₂ x - w τ₁ x = (u τ₂ x - u τ₁ x) - (v τ₂ x - v τ₁ x) := by
        simp [w, sub_sub_sub_comm]
      rw [hrew]
      calc ‖(u τ₂ x - u τ₁ x) - (v τ₂ x - v τ₁ x)‖
          ≤ ‖u τ₂ x - u τ₁ x‖ + ‖v τ₂ x - v τ₁ x‖ := norm_sub_le _ _
        _ ≤ B * |τ₂ - τ₁| + B * |τ₂ - τ₁| := add_le_add hu_mv hv_mv
        _ = 2 * B * |τ₂ - τ₁| := by ring
  have hdiff_lp : ∀ τ₁ ∈ Icc t₁ t₂, ∀ τ₂ ∈ Icc t₁ t₂,
      |lpNorm (w τ₂) ∞ volume - lpNorm (w τ₁) ∞ volume| ≤ 2 * B * |τ₂ - τ₁| ∧
      |lpNorm (w τ₂) 6 volume - lpNorm (w τ₁) 6 volume| ≤
        (2 * B * |τ₂ - τ₁|) ^ (2 / 3 : ℝ) * (2 * Real.sqrt M) ^ (1 / 3 : ℝ) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    have hm_1 := hw_mem τ₁ hτ₁
    have hm_2 := hw_mem τ₂ hτ₂
    have hmeas_diff : AEStronglyMeasurable (w τ₂ - w τ₁) volume :=
      ((hw_cont τ₂ hτ₂).sub (hw_cont τ₁ hτ₁)).aestronglyMeasurable
    have hbdd_diff : ∀ x : Space, ‖(w τ₂ - w τ₁) x‖ ≤ 2 * B * |τ₂ - τ₁| :=
      fun x => hw_lip τ₁ hτ₁ τ₂ hτ₂ x
    obtain ⟨_, hlptop_diff⟩ :=
      memLp_top_of_bdd hmeas_diff (by positivity) hbdd_diff
    have habs_top : |lpNorm (w τ₂) ∞ volume - lpNorm (w τ₁) ∞ volume| ≤
        lpNorm (w τ₂ - w τ₁) ∞ volume := by
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := w τ₂) hm_1.2.2.2 (by simp)]
      · have h1 := lpNorm_le_lpNorm_add_lpNorm_sub' (f := w τ₁) hm_2.2.2.2 (by simp)
        rw [lpNorm_sub_comm (w τ₁) (w τ₂)] at h1
        linarith
    have hm2_diff : MemLp (w τ₂ - w τ₁) 2 volume := hm_2.1.sub hm_1.1
    have hlp2_diff : lpNorm (w τ₂ - w τ₁) 2 volume ≤ 2 * Real.sqrt M := by
      calc lpNorm (w τ₂ - w τ₁) 2 volume
          ≤ lpNorm (w τ₂) 2 volume + lpNorm (w τ₁) 2 volume :=
            lpNorm_sub_le hm_2.1 (by norm_num)
        _ ≤ Real.sqrt M + Real.sqrt M := add_le_add hm_2.2.1 hm_1.2.1
        _ = 2 * Real.sqrt M := by ring
    obtain ⟨_, hlp6_diff⟩ := memLp_six_of_two_bdd hm2_diff (by positivity) hbdd_diff
    have hlp6_diff' : lpNorm (w τ₂ - w τ₁) 6 volume ≤
        (2 * B * |τ₂ - τ₁|) ^ (2 / 3 : ℝ) * (2 * Real.sqrt M) ^ (1 / 3 : ℝ) :=
      hlp6_diff.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (lpNorm_nonneg) hlp2_diff (by norm_num)) (by positivity))
    have habs_6 : |lpNorm (w τ₂) 6 volume - lpNorm (w τ₁) 6 volume| ≤
        lpNorm (w τ₂ - w τ₁) 6 volume := by
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := w τ₂) hm_1.2.2.1 (by norm_num)]
      · have h1 := lpNorm_le_lpNorm_add_lpNorm_sub' (f := w τ₁) hm_2.2.2.1 (by norm_num)
        rw [lpNorm_sub_comm (w τ₁) (w τ₂)] at h1
        linarith
    exact ⟨habs_top.trans hlptop_diff, habs_6.trans hlp6_diff'⟩
  refine ⟨fun t ht => ⟨(hw_mem t ht).1, (hw_mem t ht).2.2.1, (hw_mem t ht).2.2.2⟩, ?_, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro τ₁ hτ₁ ε hε
    let K_M : ℝ := (2 * B) ^ (2 / 3 : ℝ) * (2 * Real.sqrt M) ^ (1 / 3 : ℝ) + 1
    have hKM_pos : 0 < K_M := by positivity
    refine ⟨(ε / K_M) ^ (3 / 2 : ℝ), by positivity, fun τ₂ hτ₂ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h6 := (hdiff_lp τ₁ hτ₁ τ₂ hτ₂).2
    have hmul_pow : (2 * B * |τ₂ - τ₁|) ^ (2 / 3 : ℝ) =
        (2 * B) ^ (2 / 3 : ℝ) * |τ₂ - τ₁| ^ (2 / 3 : ℝ) :=
      Real.mul_rpow (by positivity) (abs_nonneg _)
    have hr_le : |τ₂ - τ₁| ^ (2 / 3 : ℝ) ≤ ε / K_M := by
      calc |τ₂ - τ₁| ^ (2 / 3 : ℝ)
          ≤ ((ε / K_M) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) hdist.le (by norm_num)
        _ = ε / K_M := by
            rw [← Real.rpow_mul (by positivity)]
            norm_num
    calc |lpNorm (w τ₂) 6 volume - lpNorm (w τ₁) 6 volume|
        ≤ ((2 * B) ^ (2 / 3 : ℝ) * (2 * Real.sqrt M) ^ (1 / 3 : ℝ)) *
            |τ₂ - τ₁| ^ (2 / 3 : ℝ) := by
          rw [hmul_pow] at h6
          linarith
      _ ≤ ((2 * B) ^ (2 / 3 : ℝ) * (2 * Real.sqrt M) ^ (1 / 3 : ℝ)) * (ε / K_M) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ < K_M * (ε / K_M) := by
          refine mul_lt_mul_of_pos_right ?_ (div_pos hε hKM_pos)
          dsimp only [K_M]
          linarith
      _ = ε := mul_div_cancel₀ ε hKM_pos.ne'
  · rw [Metric.continuousOn_iff]
    intro τ₁ hτ₁ ε hε
    refine ⟨ε / (2 * B + 1), by positivity, fun τ₂ hτ₂ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have htop := (hdiff_lp τ₁ hτ₁ τ₂ hτ₂).1
    calc |lpNorm (w τ₂) ∞ volume - lpNorm (w τ₁) ∞ volume|
        ≤ 2 * B * |τ₂ - τ₁| := htop
      _ ≤ (2 * B) * (ε / (2 * B + 1)) :=
          mul_le_mul_of_nonneg_left hdist.le (by positivity)
      _ < (2 * B + 1) * (ε / (2 * B + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Explicit running-supremum inequality `X(h) ≤ C₀ K + C₁ h^{1/4} X(h)² + C₂ a₀ h^{1/2} X(h)`
for `X(h) = sup_{0 ≤ η ≤ h} f(η)` of any continuous nonnegative function satisfying the
Duhamel bound on `[0, h]`. -/
theorem running_sup_bootstrap_ineq {f : ℝ → ℝ} {h C₀ C₁ C₂ K a₀ : ℝ}
    (hh : 0 ≤ h) (hf0_nn : 0 ≤ f 0) (hf_cont : ContinuousOn f (Icc 0 h))
    (hstep : ∀ Y : ℝ, 0 ≤ Y → (∀ σ ∈ Icc 0 h, f σ ≤ Y) →
      ∀ η ∈ Icc 0 h, f η ≤ C₀ * K + C₁ * h ^ (1 / 4 : ℝ) * Y ^ 2 +
        C₂ * a₀ * h ^ (1 / 2 : ℝ) * Y) :
    let X := sSup (f '' Icc 0 h)
    X ≤ C₀ * K + C₁ * h ^ (1 / 4 : ℝ) * X ^ 2 + C₂ * a₀ * h ^ (1 / 2 : ℝ) * X := by
  intro X
  have hcomp : IsCompact (f '' Icc 0 h) := isCompact_Icc.image_of_continuousOn hf_cont
  have hne : (f '' Icc 0 h).Nonempty := ⟨f 0, mem_image_of_mem f ⟨le_rfl, hh⟩⟩
  have hbdd : BddAbove (f '' Icc 0 h) := hcomp.bddAbove
  have hX_ub : ∀ σ ∈ Icc 0 h, f σ ≤ X := fun σ hσ => le_csSup hbdd (mem_image_of_mem f hσ)
  have hX_nn : 0 ≤ X := hf0_nn.trans (hX_ub 0 ⟨le_rfl, hh⟩)
  refine csSup_le hne ?_
  rintro _ ⟨η, hη, rfl⟩
  exact hstep X hX_nn hX_ub η hη

/-- Abstract quadratic bootstrap and connectedness/continuity argument:
from the Duhamel functional bound on `[0, h₁]`, there exists a universal `c ∈ (0, 1]`
depending only on `C₀, C₁, C₂ > 0` such that whenever `K ≥ 2`, `0 ≤ a₀ ≤ 1`, and
`0 ≤ h₁ ≤ c * K^{-4}`, one has `f η ≤ 2 * C₀ * K` for all `η ∈ [0, h₁]`. -/
theorem bootstrap_continuity {C₀ C₁ C₂ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {f : ℝ → ℝ} {h₁ K a₀ : ℝ},
        0 ≤ h₁ → 2 ≤ K → 0 ≤ a₀ → a₀ ≤ 1 → h₁ ≤ c * K ^ (-4 : ℝ) →
        ContinuousOn f (Icc 0 h₁) → f 0 ≤ C₀ * K →
        (∀ h ∈ Icc 0 h₁, ∀ Y : ℝ, 0 ≤ Y → (∀ σ ∈ Icc 0 h, f σ ≤ Y) →
          ∀ η ∈ Icc 0 h, f η ≤ C₀ * K + C₁ * h ^ (1 / 4 : ℝ) * Y ^ 2 +
            C₂ * a₀ * h ^ (1 / 2 : ℝ) * Y) →
        ∀ η ∈ Icc 0 h₁, f η ≤ 2 * C₀ * K := by
  let c : ℝ := min 1 (min ((1 / (16 * C₁ * C₀)) ^ 4) ((1 / (8 * C₂)) ^ 2))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_le_q : c ≤ (1 / (16 * C₁ * C₀)) ^ 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_l : c ≤ (1 / (8 * C₂)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc_pos, hc_le1, ?_⟩
  intro f h₁ K a₀ hh₁ hK ha₀0 ha₀1 hh₁_le hf_cont hf0 hstep
  have hK_pos : 0 < K := by linarith
  have hCK_pos : 0 < C₀ * K := mul_pos hC₀ hK_pos
  have himprove : ∀ h ∈ Icc 0 h₁, (∀ σ ∈ Icc 0 h, f σ ≤ 2 * C₀ * K) →
      ∀ η ∈ Icc 0 h, f η ≤ (3 / 2 : ℝ) * C₀ * K := by
    intro h hh h_in η hη
    have hh_le_cK : h ≤ c * K ^ (-4 : ℝ) := hh.2.trans hh₁_le
    have hh14 : h ^ (1 / 4 : ℝ) ≤ (1 / (16 * C₁ * C₀)) * K ^ (-1 : ℝ) := by
      calc h ^ (1 / 4 : ℝ)
          ≤ (c * K ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hh.1 hh_le_cK (by norm_num)
        _ = c ^ (1 / 4 : ℝ) * (K ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow hc_pos.le (Real.rpow_nonneg hK_pos.le _)
        _ ≤ (((1 / (16 * C₁ * C₀)) ^ 4) ^ (1 / 4 : ℝ)) * K ^ (-1 : ℝ) := by
            rw [← Real.rpow_mul hK_pos.le, show (-4 : ℝ) * (1 / 4 : ℝ) = -1 by norm_num]
            gcongr
        _ = (1 / (16 * C₁ * C₀)) * K ^ (-1 : ℝ) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
            norm_num
    have hh12 : h ^ (1 / 2 : ℝ) ≤ 1 / (8 * C₂) := by
      have hK_m2 : K ^ (-2 : ℝ) ≤ 1 := by
        calc K ^ (-2 : ℝ) ≤ (1 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)
          _ = 1 := Real.one_rpow _
      calc h ^ (1 / 2 : ℝ)
          ≤ (c * K ^ (-4 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hh.1 hh_le_cK (by norm_num)
        _ = c ^ (1 / 2 : ℝ) * (K ^ (-4 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow hc_pos.le (Real.rpow_nonneg hK_pos.le _)
        _ = c ^ (1 / 2 : ℝ) * K ^ (-2 : ℝ) := by
            rw [← Real.rpow_mul hK_pos.le]
            norm_num
        _ ≤ (((1 / (8 * C₂)) ^ 2) ^ (1 / 2 : ℝ)) * 1 :=
            mul_le_mul (Real.rpow_le_rpow hc_pos.le hc_le_l (by norm_num)) hK_m2
              (Real.rpow_nonneg hK_pos.le _) (by positivity)
        _ = 1 / (8 * C₂) := by
            rw [mul_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            norm_num
    have hq_term : C₁ * h ^ (1 / 4 : ℝ) * (2 * C₀ * K) ^ 2 ≤ (1 / 4 : ℝ) * C₀ * K := by
      have hK_inv : K ^ (-1 : ℝ) * K ^ 2 = K := by
        rw [Real.rpow_neg_one, inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hK_pos.ne']
      calc C₁ * h ^ (1 / 4 : ℝ) * (2 * C₀ * K) ^ 2
          ≤ C₁ * ((1 / (16 * C₁ * C₀)) * K ^ (-1 : ℝ)) * (4 * C₀ ^ 2 * K ^ 2) := by
            rw [show (2 * C₀ * K) ^ 2 = 4 * C₀ ^ 2 * K ^ 2 by ring]
            gcongr
        _ = (C₁ * (1 / (16 * C₁ * C₀)) * 4 * C₀ ^ 2) * (K ^ (-1 : ℝ) * K ^ 2) := by ring
        _ = (1 / 4 : ℝ) * C₀ * K := by
            rw [hK_inv]
            field_simp [hC₁.ne', hC₀.ne']
            ring
    have hl_term : C₂ * a₀ * h ^ (1 / 2 : ℝ) * (2 * C₀ * K) ≤ (1 / 4 : ℝ) * C₀ * K := by
      calc C₂ * a₀ * h ^ (1 / 2 : ℝ) * (2 * C₀ * K)
          ≤ C₂ * 1 * (1 / (8 * C₂)) * (2 * C₀ * K) := by
            have h1 : C₂ * a₀ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left ha₀1 hC₂.le
            have h2 : (C₂ * a₀) * h ^ (1 / 2 : ℝ) ≤ (C₂ * 1) * (1 / (8 * C₂)) :=
              mul_le_mul h1 hh12 (Real.rpow_nonneg hh.1 _) (by positivity)
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 / 4 : ℝ) * C₀ * K := by
            field_simp [hC₂.ne']
            ring
    have hraw := hstep h hh (2 * C₀ * K) (by positivity) h_in η hη
    linarith
  let S : Set ℝ := {h ∈ Icc 0 h₁ | ∀ η ∈ Icc 0 h, f η ≤ 2 * C₀ * K}
  have hS_eq : S = Icc 0 h₁ ∩ ⋂ θ ∈ Icc (0 : ℝ) 1,
      {h ∈ Icc 0 h₁ | f (θ * h) ≤ 2 * C₀ * K} := by
    ext h
    simp only [S, mem_inter_iff, mem_iInter]
    change (h ∈ Icc 0 h₁ ∧ ∀ η ∈ Icc 0 h, f η ≤ 2 * C₀ * K) ↔
      (h ∈ Icc 0 h₁ ∧ ∀ θ ∈ Icc (0 : ℝ) 1, h ∈ Icc 0 h₁ ∧ f (θ * h) ≤ 2 * C₀ * K)
    refine ⟨fun ⟨hh, hfor⟩ => ⟨hh, fun θ hθ => ⟨hh, hfor (θ * h) ⟨mul_nonneg hθ.1 hh.1, ?_⟩⟩⟩,
      fun ⟨hh, hθ_all⟩ => ⟨hh, fun η hη => ?_⟩⟩
    · calc θ * h ≤ 1 * h := mul_le_mul_of_nonneg_right hθ.2 hh.1
        _ = h := one_mul h
    · rcases eq_or_lt_of_le hh.1 with rfl | hh_pos
      · have hη0 : η = 0 := le_antisymm hη.2 hη.1
        subst hη0
        simpa using (hθ_all 0 ⟨le_rfl, zero_le_one⟩).2
      · have hθ : η / h ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hη.1 hh_pos.le, (div_le_one hh_pos).2 hη.2⟩
        have hval := (hθ_all (η / h) hθ).2
        rwa [div_mul_cancel₀ η hh_pos.ne'] at hval
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine isClosed_Icc.inter (isClosed_biInter fun θ hθ => ?_)
    have hg_cont : ContinuousOn (fun h : ℝ => f (θ * h)) (Icc 0 h₁) := by
      refine hf_cont.comp (continuous_const.mul continuous_id).continuousOn fun h hh => ?_
      refine ⟨mul_nonneg hθ.1 hh.1, ?_⟩
      calc θ * h ≤ 1 * h := mul_le_mul_of_nonneg_right hθ.2 hh.1
        _ = h := one_mul h
        _ ≤ h₁ := hh.2
    have hpre := hg_cont.preimage_isClosed_of_isClosed (t := Iic (2 * C₀ * K))
      isClosed_Icc isClosed_Iic
    convert hpre using 1
    ext h
    simp [and_comm]
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hh₁⟩, fun η hη => ?_⟩
    have hη0 : η = 0 := le_antisymm hη.2 hη.1
    subst hη0
    linarith
  have hS_bdd : BddAbove S := ⟨h₁, fun h hh => hh.1.2⟩
  let hstar : ℝ := sSup S
  have hhstar_mem : hstar ∈ S := hS_closed.csSup_mem ⟨0, h0_mem⟩ hS_bdd
  have hhstar_eq : hstar = h₁ := by
    refine le_antisymm hhstar_mem.1.2 ?_
    by_contra hlt
    replace hlt : hstar < h₁ := lt_of_not_ge hlt
    have hstrict := himprove hstar hhstar_mem.1 hhstar_mem.2
    obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
      Metric.continuousOn_iff.1 hf_cont hstar hhstar_mem.1 ((1 / 2 : ℝ) * C₀ * K) (by positivity)
    let h' : ℝ := min h₁ (hstar + δ / 2)
    have hh'_gt : hstar < h' := lt_min hlt (by linarith)
    have hh'_Icc : h' ∈ Icc 0 h₁ := ⟨hhstar_mem.1.1.trans hh'_gt.le, min_le_left _ _⟩
    have hh'_S : h' ∈ S := by
      refine ⟨hh'_Icc, fun η hη => ?_⟩
      rcases le_or_gt η hstar with hle | hgt
      · linarith [hstrict η ⟨hη.1, hle⟩]
      · have hη_Icc : η ∈ Icc 0 h₁ := ⟨hη.1, hη.2.trans hh'_Icc.2⟩
        have hdist : dist η hstar < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
          have hle2 : h' ≤ hstar + δ / 2 := min_le_right _ _
          linarith [hη.2]
        have hf_dist := hδ_cont η hη_Icc hdist
        rw [Real.dist_eq] at hf_dist
        have hf_hstar : f hstar ≤ (3 / 2 : ℝ) * C₀ * K :=
          hstrict hstar ⟨hhstar_mem.1.1, le_rfl⟩
        linarith [(abs_lt.1 hf_dist).2]
    exact (le_csSup hS_bdd hh'_S).not_gt hh'_gt
  rw [hhstar_eq] at hhstar_mem
  exact hhstar_mem.2

/-! ## Modular Duhamel bilinear term estimates -/

/-- `L⁶` bound on `duhamelTerm w w s η` from `L³ → L⁶` Oseen smoothing (`(η - σ)^{-3/4}`). -/
theorem duhamel_quadratic_L6 {w : Velocity} {s η h Y C36 : ℝ}
    (hOseen_mink : ∀ (F G : Velocity) (s h : ℝ) (q : ℝ≥0∞) (b : ℝ → ℝ),
      1 ≤ q → 0 < h → smooth F univ (Icc s (s + h)) → smooth G univ (Icc s (s + h)) →
      IntegrableOn b (Ioo 0 h) volume →
      (∀ σ ∈ Ioo 0 h, 0 ≤ b σ ∧
        MemLp (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ∧
        lpNorm (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ≤ b σ) →
      MemLp (duhamelTerm F G s h) q volume ∧
      lpNorm (duhamelTerm F G s h) q volume ≤ ∫ σ in Ioo 0 h, b σ)
    (hC36 : 0 < C36)
    (hO36 : ∀ (τ : ℝ) (F G : Space → Space), 0 < τ →
      AEStronglyMeasurable F volume → AEStronglyMeasurable G volume →
      MemLp (fun x => ‖F x‖ * ‖G x‖) 3 volume →
      MemLp (oseenStep τ F G) 6 volume ∧
      lpNorm (oseenStep τ F G) 6 volume ≤
        C36 * τ ^ (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * (1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)) *
          lpNorm (fun x => ‖F x‖ * ‖G x‖) 3 volume)
    (hη_pos : 0 < η) (hη_le : η ≤ h) (hY : 0 ≤ Y)
    (hw_sm : smooth w univ (Icc s (s + η)))
    (hw_L6 : ∀ σ ∈ Ioo 0 η, MemLp (w (s + σ)) 6 volume ∧ lpNorm (w (s + σ)) 6 volume ≤ Y) :
    MemLp (duhamelTerm w w s η) 6 volume ∧
      lpNorm (duhamelTerm w w s η) 6 volume ≤ 4 * C36 * h ^ (1 / 4 : ℝ) * Y ^ 2 := by
  obtain ⟨hint_34, hval_34⟩ := singular_integral_three_fourths hη_pos
  obtain ⟨hm, hle⟩ := hOseen_mink w w s η 6
    (fun σ => C36 * Y ^ 2 * (η - σ) ^ (-(3 / 4 : ℝ)))
    (by norm_num) hη_pos hw_sm hw_sm (hint_34.const_mul _) fun σ hσ => by
      obtain ⟨hw6_m, hw6_Y⟩ := hw_L6 σ hσ
      obtain ⟨hpm, hple⟩ := memLp_mul_L6_L6 hw6_m hw6_m
      obtain ⟨hos_m, hos_le⟩ := hO36 (η - σ) (w (s + σ)) (w (s + σ))
        (sub_pos.2 hσ.2) hw6_m.aestronglyMeasurable hw6_m.aestronglyMeasurable hpm
      have hexp : (-(1 / 2 : ℝ) - (3 / 2 : ℝ) *
          (1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)) = -(3 / 4 : ℝ) := by norm_num
      rw [hexp] at hos_le
      have hsub_nn : 0 ≤ (η - σ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (sub_pos.2 hσ.2).le _
      refine ⟨by positivity, hos_m, ?_⟩
      calc lpNorm (oseenStep (η - σ) (w (s + σ)) (w (s + σ))) 6 volume
          ≤ C36 * (η - σ) ^ (-(3 / 4 : ℝ)) * (Y * Y) :=
            hos_le.trans (mul_le_mul_of_nonneg_left
              (hple.trans (mul_le_mul hw6_Y hw6_Y (lpNorm_nonneg) hY))
              (mul_nonneg hC36.le hsub_nn))
        _ = C36 * Y ^ 2 * (η - σ) ^ (-(3 / 4 : ℝ)) := by ring
  refine ⟨hm, ?_⟩
  rw [integral_const_mul, hval_34] at hle
  have hmono : η ^ (1 / 4 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hη_pos.le hη_le (by norm_num)
  calc lpNorm (duhamelTerm w w s η) 6 volume
      ≤ C36 * Y ^ 2 * (4 * η ^ (1 / 4 : ℝ)) := hle
    _ ≤ C36 * Y ^ 2 * (4 * h ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by norm_num)) (by positivity)
    _ = 4 * C36 * h ^ (1 / 4 : ℝ) * Y ^ 2 := by ring

/-- `η^{1/4} L^∞` bound on `duhamelTerm w w s η` from `L⁶ → L^∞` Oseen smoothing. -/
theorem duhamel_quadratic_Ltop {w : Velocity} {s η h Y C6t : ℝ}
    (hOseen_mink : ∀ (F G : Velocity) (s h : ℝ) (q : ℝ≥0∞) (b : ℝ → ℝ),
      1 ≤ q → 0 < h → smooth F univ (Icc s (s + h)) → smooth G univ (Icc s (s + h)) →
      IntegrableOn b (Ioo 0 h) volume →
      (∀ σ ∈ Ioo 0 h, 0 ≤ b σ ∧
        MemLp (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ∧
        lpNorm (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ≤ b σ) →
      MemLp (duhamelTerm F G s h) q volume ∧
      lpNorm (duhamelTerm F G s h) q volume ≤ ∫ σ in Ioo 0 h, b σ)
    (hC6t : 0 < C6t)
    (hO6t : ∀ (τ : ℝ) (F G : Space → Space), 0 < τ →
      AEStronglyMeasurable F volume → AEStronglyMeasurable G volume →
      MemLp (fun x => ‖F x‖ * ‖G x‖) 6 volume →
      MemLp (oseenStep τ F G) ∞ volume ∧
      lpNorm (oseenStep τ F G) ∞ volume ≤
        C6t * τ ^ (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * (1 / (6 : ℝ≥0∞).toReal - 1 / (∞ : ℝ≥0∞).toReal)) *
          lpNorm (fun x => ‖F x‖ * ‖G x‖) 6 volume)
    (hη_pos : 0 < η) (hη_le : η ≤ h) (hY : 0 ≤ Y)
    (hw_sm : smooth w univ (Icc s (s + η)))
    (hw_6t : ∀ σ ∈ Ioo 0 η,
      MemLp (w (s + σ)) 6 volume ∧ lpNorm (w (s + σ)) 6 volume ≤ Y ∧
      MemLp (w (s + σ)) ∞ volume ∧ lpNorm (w (s + σ)) ∞ volume ≤ Y * σ ^ (-(1 / 4 : ℝ))) :
    MemLp (duhamelTerm w w s η) ∞ volume ∧
      η ^ (1 / 4 : ℝ) * lpNorm (duhamelTerm w w s η) ∞ volume ≤
        8 * C6t * h ^ (1 / 4 : ℝ) * Y ^ 2 := by
  obtain ⟨hint_bc, hval_bc⟩ := singular_integral_beta_const hη_pos
  obtain ⟨hm, hle⟩ := hOseen_mink w w s η ∞
    (fun σ => C6t * Y ^ 2 * ((η - σ) ^ (-(3 / 4 : ℝ)) * σ ^ (-(1 / 4 : ℝ))))
    le_top hη_pos hw_sm hw_sm (hint_bc.const_mul _) fun σ hσ => by
      obtain ⟨hw6_m, hw6_Y, hwt_m, hwt_Y⟩ := hw_6t σ hσ
      obtain ⟨hpm, hple⟩ := memLp_mul_L6_Ltop hw6_m hwt_m
      obtain ⟨hos_m, hos_le⟩ := hO6t (η - σ) (w (s + σ)) (w (s + σ))
        (sub_pos.2 hσ.2) hw6_m.aestronglyMeasurable hw6_m.aestronglyMeasurable hpm
      have hexp : (-(1 / 2 : ℝ) - (3 / 2 : ℝ) *
          (1 / (6 : ℝ≥0∞).toReal - 1 / (∞ : ℝ≥0∞).toReal)) = -(3 / 4 : ℝ) := by norm_num
      rw [hexp] at hos_le
      have h1 : 0 ≤ (η - σ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (sub_pos.2 hσ.2).le _
      have h2 : 0 ≤ σ ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hσ.1.le _
      refine ⟨by positivity, hos_m, ?_⟩
      calc lpNorm (oseenStep (η - σ) (w (s + σ)) (w (s + σ))) ∞ volume
          ≤ C6t * (η - σ) ^ (-(3 / 4 : ℝ)) * (Y * (Y * σ ^ (-(1 / 4 : ℝ)))) :=
            hos_le.trans (mul_le_mul_of_nonneg_left
              (hple.trans (mul_le_mul hw6_Y hwt_Y (lpNorm_nonneg) hY))
              (mul_nonneg hC6t.le h1))
        _ = C6t * Y ^ 2 * ((η - σ) ^ (-(3 / 4 : ℝ)) * σ ^ (-(1 / 4 : ℝ))) := by ring
  refine ⟨hm, ?_⟩
  rw [integral_const_mul] at hle
  have h1 : lpNorm (duhamelTerm w w s η) ∞ volume ≤ 8 * C6t * Y ^ 2 := by
    calc lpNorm (duhamelTerm w w s η) ∞ volume
        ≤ C6t * Y ^ 2 * 8 :=
          hle.trans (mul_le_mul_of_nonneg_left hval_bc (by positivity))
      _ = 8 * C6t * Y ^ 2 := by ring
  have hmono : η ^ (1 / 4 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hη_pos.le hη_le (by norm_num)
  calc η ^ (1 / 4 : ℝ) * lpNorm (duhamelTerm w w s η) ∞ volume
      ≤ h ^ (1 / 4 : ℝ) * (8 * C6t * Y ^ 2) :=
        mul_le_mul hmono h1 (lpNorm_nonneg) (Real.rpow_nonneg (hη_pos.le.trans hη_le) _)
    _ = 8 * C6t * h ^ (1 / 4 : ℝ) * Y ^ 2 := by ring

/-- `L⁶` bound on `duhamelTerm F G s η` from `L⁶ → L⁶` Oseen `L¹` kernel estimate. -/
theorem duhamel_mixed_L6 {F G : Velocity} {s η h a₀ Y C66 : ℝ}
    (hOseen_mink : ∀ (F G : Velocity) (s h : ℝ) (q : ℝ≥0∞) (b : ℝ → ℝ),
      1 ≤ q → 0 < h → smooth F univ (Icc s (s + h)) → smooth G univ (Icc s (s + h)) →
      IntegrableOn b (Ioo 0 h) volume →
      (∀ σ ∈ Ioo 0 h, 0 ≤ b σ ∧
        MemLp (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ∧
        lpNorm (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ≤ b σ) →
      MemLp (duhamelTerm F G s h) q volume ∧
      lpNorm (duhamelTerm F G s h) q volume ≤ ∫ σ in Ioo 0 h, b σ)
    (hC66 : 0 < C66)
    (hO66 : ∀ (τ : ℝ) (F G : Space → Space), 0 < τ →
      AEStronglyMeasurable F volume → AEStronglyMeasurable G volume →
      MemLp (fun x => ‖F x‖ * ‖G x‖) 6 volume →
      MemLp (oseenStep τ F G) 6 volume ∧
      lpNorm (oseenStep τ F G) 6 volume ≤
        C66 * τ ^ (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * (1 / (6 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)) *
          lpNorm (fun x => ‖F x‖ * ‖G x‖) 6 volume)
    (hη_pos : 0 < η) (hη_le : η ≤ h) (ha₀ : 0 ≤ a₀) (hY : 0 ≤ Y)
    (hF_sm : smooth F univ (Icc s (s + η))) (hG_sm : smooth G univ (Icc s (s + η)))
    (hFG : ∀ σ ∈ Ioo 0 η, AEStronglyMeasurable (F (s + σ)) volume ∧
      AEStronglyMeasurable (G (s + σ)) volume ∧
      MemLp (fun x => ‖F (s + σ) x‖ * ‖G (s + σ) x‖) 6 volume ∧
      lpNorm (fun x => ‖F (s + σ) x‖ * ‖G (s + σ) x‖) 6 volume ≤ a₀ * Y) :
    MemLp (duhamelTerm F G s η) 6 volume ∧
      lpNorm (duhamelTerm F G s η) 6 volume ≤ 2 * C66 * a₀ * h ^ (1 / 2 : ℝ) * Y := by
  obtain ⟨hint_12, hval_12⟩ := singular_integral_half hη_pos
  obtain ⟨hm, hle⟩ := hOseen_mink F G s η 6
    (fun σ => C66 * (a₀ * Y) * (η - σ) ^ (-(1 / 2 : ℝ)))
    (by norm_num) hη_pos hF_sm hG_sm (hint_12.const_mul _) fun σ hσ => by
      obtain ⟨hFm, hGm, hpm, hple⟩ := hFG σ hσ
      obtain ⟨hos_m, hos_le⟩ := hO66 (η - σ) (F (s + σ)) (G (s + σ))
        (sub_pos.2 hσ.2) hFm hGm hpm
      have hexp : (-(1 / 2 : ℝ) - (3 / 2 : ℝ) *
          (1 / (6 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp] at hos_le
      have hsub_nn : 0 ≤ (η - σ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_pos.2 hσ.2).le _
      refine ⟨by positivity, hos_m, ?_⟩
      calc lpNorm (oseenStep (η - σ) (F (s + σ)) (G (s + σ))) 6 volume
          ≤ C66 * (η - σ) ^ (-(1 / 2 : ℝ)) * (a₀ * Y) :=
            hos_le.trans (mul_le_mul_of_nonneg_left hple (mul_nonneg hC66.le hsub_nn))
        _ = C66 * (a₀ * Y) * (η - σ) ^ (-(1 / 2 : ℝ)) := by ring
  refine ⟨hm, ?_⟩
  rw [integral_const_mul, hval_12] at hle
  have hmono : η ^ (1 / 2 : ℝ) ≤ h ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hη_pos.le hη_le (by norm_num)
  calc lpNorm (duhamelTerm F G s η) 6 volume
      ≤ C66 * (a₀ * Y) * (2 * η ^ (1 / 2 : ℝ)) := hle
    _ ≤ C66 * (a₀ * Y) * (2 * h ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by norm_num)) (by positivity)
    _ = 2 * C66 * a₀ * h ^ (1 / 2 : ℝ) * Y := by ring

/-- `η^{1/4} L^∞` bound on `duhamelTerm F G s η` from `L^∞ → L^∞` Oseen `L¹` kernel estimate. -/
theorem duhamel_mixed_Ltop {F G : Velocity} {s η h a₀ Y Ctt : ℝ}
    (hOseen_mink : ∀ (F G : Velocity) (s h : ℝ) (q : ℝ≥0∞) (b : ℝ → ℝ),
      1 ≤ q → 0 < h → smooth F univ (Icc s (s + h)) → smooth G univ (Icc s (s + h)) →
      IntegrableOn b (Ioo 0 h) volume →
      (∀ σ ∈ Ioo 0 h, 0 ≤ b σ ∧
        MemLp (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ∧
        lpNorm (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ≤ b σ) →
      MemLp (duhamelTerm F G s h) q volume ∧
      lpNorm (duhamelTerm F G s h) q volume ≤ ∫ σ in Ioo 0 h, b σ)
    (hCtt : 0 < Ctt)
    (hOtt : ∀ (τ : ℝ) (F G : Space → Space), 0 < τ →
      AEStronglyMeasurable F volume → AEStronglyMeasurable G volume →
      MemLp (fun x => ‖F x‖ * ‖G x‖) ∞ volume →
      MemLp (oseenStep τ F G) ∞ volume ∧
      lpNorm (oseenStep τ F G) ∞ volume ≤
        Ctt * τ ^ (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * (1 / (∞ : ℝ≥0∞).toReal - 1 / (∞ : ℝ≥0∞).toReal)) *
          lpNorm (fun x => ‖F x‖ * ‖G x‖) ∞ volume)
    (hη_pos : 0 < η) (hη_le : η ≤ h) (ha₀ : 0 ≤ a₀) (hY : 0 ≤ Y)
    (hF_sm : smooth F univ (Icc s (s + η))) (hG_sm : smooth G univ (Icc s (s + η)))
    (hFG : ∀ σ ∈ Ioo 0 η, AEStronglyMeasurable (F (s + σ)) volume ∧
      AEStronglyMeasurable (G (s + σ)) volume ∧
      MemLp (fun x => ‖F (s + σ) x‖ * ‖G (s + σ) x‖) ∞ volume ∧
      lpNorm (fun x => ‖F (s + σ) x‖ * ‖G (s + σ) x‖) ∞ volume ≤
        a₀ * Y * σ ^ (-(1 / 4 : ℝ))) :
    MemLp (duhamelTerm F G s η) ∞ volume ∧
      η ^ (1 / 4 : ℝ) * lpNorm (duhamelTerm F G s η) ∞ volume ≤
        4 * Ctt * a₀ * h ^ (1 / 2 : ℝ) * Y := by
  obtain ⟨hint_bf, hval_bf⟩ := singular_integral_beta_fourth hη_pos
  obtain ⟨hm, hle⟩ := hOseen_mink F G s η ∞
    (fun σ => Ctt * (a₀ * Y) * ((η - σ) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 4 : ℝ))))
    le_top hη_pos hF_sm hG_sm (hint_bf.const_mul _) fun σ hσ => by
      obtain ⟨hFm, hGm, hpm, hple⟩ := hFG σ hσ
      obtain ⟨hos_m, hos_le⟩ := hOtt (η - σ) (F (s + σ)) (G (s + σ))
        (sub_pos.2 hσ.2) hFm hGm hpm
      have hexp : (-(1 / 2 : ℝ) - (3 / 2 : ℝ) *
          (1 / (∞ : ℝ≥0∞).toReal - 1 / (∞ : ℝ≥0∞).toReal)) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp] at hos_le
      have h1 : 0 ≤ (η - σ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_pos.2 hσ.2).le _
      have h2 : 0 ≤ σ ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hσ.1.le _
      refine ⟨by positivity, hos_m, ?_⟩
      calc lpNorm (oseenStep (η - σ) (F (s + σ)) (G (s + σ))) ∞ volume
          ≤ Ctt * (η - σ) ^ (-(1 / 2 : ℝ)) * (a₀ * Y * σ ^ (-(1 / 4 : ℝ))) :=
            hos_le.trans (mul_le_mul_of_nonneg_left hple (mul_nonneg hCtt.le h1))
        _ = Ctt * (a₀ * Y) * ((η - σ) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 4 : ℝ))) := by ring
  refine ⟨hm, ?_⟩
  rw [integral_const_mul] at hle
  have h1 : lpNorm (duhamelTerm F G s η) ∞ volume ≤ 4 * Ctt * a₀ * Y * η ^ (1 / 4 : ℝ) := by
    calc lpNorm (duhamelTerm F G s η) ∞ volume
        ≤ Ctt * (a₀ * Y) * (4 * η ^ (1 / 4 : ℝ)) :=
          hle.trans (mul_le_mul_of_nonneg_left hval_bf (by positivity))
      _ = 4 * Ctt * a₀ * Y * η ^ (1 / 4 : ℝ) := by ring
  have hmult := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hη_pos.le (1 / 4 : ℝ))
  have hsq : η ^ (1 / 4 : ℝ) * (4 * Ctt * a₀ * Y * η ^ (1 / 4 : ℝ)) =
      4 * Ctt * a₀ * η ^ (1 / 2 : ℝ) * Y := by
    calc η ^ (1 / 4 : ℝ) * (4 * Ctt * a₀ * Y * η ^ (1 / 4 : ℝ))
        = 4 * Ctt * a₀ * (η ^ (1 / 4 : ℝ) * η ^ (1 / 4 : ℝ)) * Y := by ring
      _ = 4 * Ctt * a₀ * η ^ (1 / 2 : ℝ) * Y := by
          rw [← Real.rpow_add hη_pos]
          norm_num
  rw [hsq] at hmult
  have hmono : η ^ (1 / 2 : ℝ) ≤ h ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hη_pos.le hη_le (by norm_num)
  exact hmult.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmono (by positivity)) hY)

/-- `L³` bound on `duhamelTerm w w s h` from `L³ → L³` Oseen `L¹` kernel estimate. -/
theorem duhamel_quadratic_L3 {w : Velocity} {s h Y C33 : ℝ}
    (hOseen_mink : ∀ (F G : Velocity) (s h : ℝ) (q : ℝ≥0∞) (b : ℝ → ℝ),
      1 ≤ q → 0 < h → smooth F univ (Icc s (s + h)) → smooth G univ (Icc s (s + h)) →
      IntegrableOn b (Ioo 0 h) volume →
      (∀ σ ∈ Ioo 0 h, 0 ≤ b σ ∧
        MemLp (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ∧
        lpNorm (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ≤ b σ) →
      MemLp (duhamelTerm F G s h) q volume ∧
      lpNorm (duhamelTerm F G s h) q volume ≤ ∫ σ in Ioo 0 h, b σ)
    (hC33 : 0 < C33)
    (hO33 : ∀ (τ : ℝ) (F G : Space → Space), 0 < τ →
      AEStronglyMeasurable F volume → AEStronglyMeasurable G volume →
      MemLp (fun x => ‖F x‖ * ‖G x‖) 3 volume →
      MemLp (oseenStep τ F G) 3 volume ∧
      lpNorm (oseenStep τ F G) 3 volume ≤
        C33 * τ ^ (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * (1 / (3 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal)) *
          lpNorm (fun x => ‖F x‖ * ‖G x‖) 3 volume)
    (hh_pos : 0 < h) (hY : 0 ≤ Y)
    (hw_sm : smooth w univ (Icc s (s + h)))
    (hw_L6 : ∀ σ ∈ Ioo 0 h, MemLp (w (s + σ)) 6 volume ∧ lpNorm (w (s + σ)) 6 volume ≤ Y) :
    MemLp (duhamelTerm w w s h) 3 volume ∧
      lpNorm (duhamelTerm w w s h) 3 volume ≤ 2 * C33 * Y ^ 2 * h ^ (1 / 2 : ℝ) := by
  obtain ⟨hint_12, hval_12⟩ := singular_integral_half hh_pos
  obtain ⟨hm, hle⟩ := hOseen_mink w w s h 3
    (fun σ => C33 * Y ^ 2 * (h - σ) ^ (-(1 / 2 : ℝ)))
    (by norm_num) hh_pos hw_sm hw_sm (hint_12.const_mul _) fun σ hσ => by
      obtain ⟨hw6_m, hw6_Y⟩ := hw_L6 σ hσ
      obtain ⟨hpm, hple⟩ := memLp_mul_L6_L6 hw6_m hw6_m
      obtain ⟨hos_m, hos_le⟩ := hO33 (h - σ) (w (s + σ)) (w (s + σ))
        (sub_pos.2 hσ.2) hw6_m.aestronglyMeasurable hw6_m.aestronglyMeasurable hpm
      have hexp : (-(1 / 2 : ℝ) - (3 / 2 : ℝ) *
          (1 / (3 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal)) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp] at hos_le
      have hsub_nn : 0 ≤ (h - σ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_pos.2 hσ.2).le _
      refine ⟨by positivity, hos_m, ?_⟩
      calc lpNorm (oseenStep (h - σ) (w (s + σ)) (w (s + σ))) 3 volume
          ≤ C33 * (h - σ) ^ (-(1 / 2 : ℝ)) * (Y * Y) :=
            hos_le.trans (mul_le_mul_of_nonneg_left
              (hple.trans (mul_le_mul hw6_Y hw6_Y (lpNorm_nonneg) hY))
              (mul_nonneg hC33.le hsub_nn))
        _ = C33 * Y ^ 2 * (h - σ) ^ (-(1 / 2 : ℝ)) := by ring
  refine ⟨hm, ?_⟩
  rw [integral_const_mul, hval_12] at hle
  calc lpNorm (duhamelTerm w w s h) 3 volume
      ≤ C33 * Y ^ 2 * (2 * h ^ (1 / 2 : ℝ)) := hle
    _ = 2 * C33 * Y ^ 2 * h ^ (1 / 2 : ℝ) := by ring

/-! ## Quantitative regular interval estimates `(2.4)` and `(2.5)` -/

/-- Equation `(2.4)` (`eq:epoch-smooth`) on `[0, h₁]`:
for `0 < h₁ ≤ c K^{-4}` with `[s, s + h₁] ⊆ (-1, 0] ∩ J`, every `η ∈ [0, h₁]` satisfies
`‖w(s+η)‖₆ + η^{1/4} ‖w(s+η)‖_∞ ≤ C K` (and pointwise `η^{1/4} ‖w(s+η, x)‖ ≤ C K`). -/
theorem regular_time_smooth
    (hSob : Sobolev3D) (hHeat : HeatSemigroup3D)
    (hOseen : OseenPropagator3D) (hDuh : DuhamelDifference) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ (u v : Velocity) (p : Pressure) (J : Set ℝ) (a₀ M s K h₁ : ℝ),
        ClassicalFlow u p J → smallMild v a₀ → 0 ≤ a₀ → a₀ ≤ 1 → 0 ≤ M →
        let w := u - v
        (∀ t ∈ Ioc (-1 : ℝ) 0 ∩ J,
          Integrable (fun x => ‖w t x‖ ^ 2) volume ∧ energy (w t) univ ≤ M) →
        -(7 / 8 : ℝ) ≤ s → s < 0 → 2 ≤ K →
        Integrable (fun x => gradSq (w s) x) volume →
        Real.sqrt (∫ x, gradSq (w s) x) ≤ K →
        0 < h₁ → h₁ ≤ c * K ^ (-4 : ℝ) → Icc s (s + h₁) ⊆ Ioc (-1) 0 ∩ J →
        ∀ η ∈ Icc 0 h₁,
          MemLp (w (s + η)) 6 volume ∧ MemLp (w (s + η)) ∞ volume ∧
          lpNorm (w (s + η)) 6 volume +
            η ^ (1 / 4 : ℝ) * lpNorm (w (s + η)) ∞ volume ≤ C * K ∧
          ∀ x : Space, η ^ (1 / 4 : ℝ) * ‖w (s + η) x‖ ≤ C * K := by
  obtain ⟨C_sob, hC_sob, hSob_fn⟩ := hSob
  obtain ⟨C_heat, hC_heat, hHeat_6top, _⟩ := hHeat
  obtain ⟨hOseen_step, hOseen_mink⟩ := hOseen
  obtain ⟨C36, hC36, hO36⟩ := hOseen_step 3 6 (by norm_num) (by norm_num)
  obtain ⟨C6t, hC6t, hO6t⟩ := hOseen_step 6 ∞ (by norm_num) le_top
  obtain ⟨C66, hC66, hO66⟩ := hOseen_step 6 6 (by norm_num) le_rfl
  obtain ⟨Ctt, hCtt, hOtt⟩ := hOseen_step ∞ ∞ le_top le_rfl
  let C₀ : ℝ := (1 + 2 * C_heat) * C_sob
  let C₁ : ℝ := 4 * C36 + 8 * C6t
  let C₂ : ℝ := 4 * C66 + 8 * Ctt
  obtain ⟨c, hc_pos, hc_le1, hboot⟩ :=
    bootstrap_continuity (C₀ := C₀) (C₁ := C₁) (C₂ := C₂)
      (by positivity) (by positivity) (by positivity)
  refine ⟨c, 2 * C₀, hc_pos, hc_le1, by positivity, ?_⟩
  intro u v p J a₀ M s K h₁ hflow hmild ha₀0 ha₀1 hM w hw_en _ _ hK hw_gi hw_gl
    hh₁_pos hh₁_le hsub₁
  obtain ⟨hDuh_eq, hDuh_reg⟩ := hDuh u v p J a₀ hflow hmild
  obtain ⟨B, hB0, hu_bdd, hderiv⟩ := hDuh_reg s (s + h₁) (by linarith) hsub₁
  obtain ⟨hw_mem, hw6_cont, hwtop_cont⟩ :=
    continuousOn_lpNorm_six_and_top hflow.velocity hmild.1 ha₀0 hmild.2.1 hM hw_en
      hsub₁ hB0 hu_bdd hderiv
  let f : ℝ → ℝ := fun η =>
    lpNorm (w (s + η)) 6 volume + η ^ (1 / 4 : ℝ) * lpNorm (w (s + η)) ∞ volume
  have hf_cont : ContinuousOn f (Icc 0 h₁) := by
    have hshift : MapsTo (fun η : ℝ => s + η) (Icc 0 h₁) (Icc s (s + h₁)) :=
      fun η hη => ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have hc6 := hw6_cont.comp (continuous_const.add continuous_id).continuousOn hshift
    have hct := hwtop_cont.comp (continuous_const.add continuous_id).continuousOn hshift
    have hcr : ContinuousOn (fun η : ℝ => η ^ (1 / 4 : ℝ)) (Icc 0 h₁) :=
      (Continuous.rpow_const continuous_id fun _ => Or.inr (by norm_num)).continuousOn
    exact hc6.add (hcr.mul hct)
  have hs_mem : s ∈ Icc s (s + h₁) := ⟨le_rfl, by linarith⟩
  have hws_cd : ContDiff ℝ ∞ (w s) :=
    (contDiff_slice_of_smooth hflow.velocity (hsub₁ hs_mem).2).sub
      (contDiff_slice_of_smooth hmild.1 (hsub₁ hs_mem).1)
  obtain ⟨hws6_mem, hws6_le⟩ :=
    hSob_fn (w s) hws_cd (hw_en s (hsub₁ hs_mem)).1 hw_gi
  have hws6_K : lpNorm (w s) 6 volume ≤ C_sob * K :=
    hws6_le.trans (mul_le_mul_of_nonneg_left hw_gl hC_sob.le)
  have hf0 : f 0 ≤ C₀ * K := by
    dsimp only [f]
    rw [add_zero, Real.zero_rpow (by norm_num), zero_mul, add_zero]
    have h1 : 1 * (C_sob * K) ≤ (1 + 2 * C_heat) * (C_sob * K) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    dsimp only [C₀]
    linarith
  have hw_sm_all : smooth w univ (Icc s (s + h₁)) :=
    (hflow.velocity.mono (prod_mono (fun t ht => (hsub₁ ht).2) Subset.rfl)).sub
      (hmild.1.mono (prod_mono (fun t ht => (hsub₁ ht).1) Subset.rfl))
  have hv_sm_all : smooth v univ (Icc s (s + h₁)) :=
    hmild.1.mono (prod_mono (fun t ht => (hsub₁ ht).1) Subset.rfl)
  have hstep : ∀ h ∈ Icc 0 h₁, ∀ Y : ℝ, 0 ≤ Y → (∀ σ ∈ Icc 0 h, f σ ≤ Y) →
      ∀ η ∈ Icc 0 h, f η ≤ C₀ * K + C₁ * h ^ (1 / 4 : ℝ) * Y ^ 2 +
        C₂ * a₀ * h ^ (1 / 2 : ℝ) * Y := by
    intro h hh Y hY hY_ub η hη
    rcases eq_or_lt_of_le hη.1 with rfl | hη_pos
    · have hh14_nn : 0 ≤ h ^ (1 / 4 : ℝ) := Real.rpow_nonneg hh.1 _
      have hh12_nn : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh.1 _
      have hnn1 : 0 ≤ C₁ * h ^ (1 / 4 : ℝ) * Y ^ 2 := by positivity
      have hnn2 : 0 ≤ C₂ * a₀ * h ^ (1 / 2 : ℝ) * Y := by positivity
      linarith [hf0]
    · have hsub_η : Icc s (s + η) ⊆ Icc s (s + h₁) :=
        fun t ht => ⟨ht.1, ht.2.trans (by linarith [hη.2, hh.2])⟩
      have hw_sm_η : smooth w univ (Icc s (s + η)) :=
        hw_sm_all.mono (prod_mono hsub_η Subset.rfl)
      have hv_sm_η : smooth v univ (Icc s (s + η)) :=
        hv_sm_all.mono (prod_mono hsub_η Subset.rfl)
      have hσ_bounds : ∀ σ ∈ Ioo 0 η,
          MemLp (w (s + σ)) 6 volume ∧ lpNorm (w (s + σ)) 6 volume ≤ Y ∧
          MemLp (w (s + σ)) ∞ volume ∧ lpNorm (w (s + σ)) ∞ volume ≤ Y * σ ^ (-(1 / 4 : ℝ)) ∧
          MemLp (v (s + σ)) ∞ volume ∧ lpNorm (v (s + σ)) ∞ volume ≤ a₀ := by
        intro σ hσ
        have hσ_pos : 0 < σ := hσ.1
        have hσ_Icc : s + σ ∈ Icc s (s + h₁) :=
          ⟨by linarith [hσ.1], by linarith [hσ.2, hη.2, hh.2]⟩
        have hwm := hw_mem (s + σ) hσ_Icc
        have hvw_meas : AEStronglyMeasurable (v (s + σ)) volume :=
          (contDiff_slice_of_smooth hmild.1 (hsub₁ hσ_Icc).1).continuous.aestronglyMeasurable
        obtain ⟨hv_top, hv_lp⟩ :=
          memLp_top_of_bdd hvw_meas ha₀0 (hmild.2.1 (s + σ) (hsub₁ hσ_Icc).1)
        have hfσ : f σ ≤ Y := hY_ub σ ⟨hσ_pos.le, hσ.2.le.trans hη.2⟩
        have hw6_Y : lpNorm (w (s + σ)) 6 volume ≤ Y := by
          dsimp only [f] at hfσ
          have hnn : 0 ≤ σ ^ (1 / 4 : ℝ) * lpNorm (w (s + σ)) ∞ volume :=
            mul_nonneg (Real.rpow_nonneg hσ_pos.le _) (lpNorm_nonneg)
          linarith
        have hwt_Y : lpNorm (w (s + σ)) ∞ volume ≤ Y * σ ^ (-(1 / 4 : ℝ)) := by
          dsimp only [f] at hfσ
          have h1 : σ ^ (1 / 4 : ℝ) * lpNorm (w (s + σ)) ∞ volume ≤ Y := by
            linarith [lpNorm_nonneg (f := w (s + σ)) (p := 6) (μ := volume)]
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hσ_pos.le (-(1 / 4 : ℝ)))
          have hcancel : σ ^ (1 / 4 : ℝ) * lpNorm (w (s + σ)) ∞ volume * σ ^ (-(1 / 4 : ℝ)) =
              lpNorm (w (s + σ)) ∞ volume := by
            calc σ ^ (1 / 4 : ℝ) * lpNorm (w (s + σ)) ∞ volume * σ ^ (-(1 / 4 : ℝ))
                = (σ ^ (1 / 4 : ℝ) * σ ^ (-(1 / 4 : ℝ))) * lpNorm (w (s + σ)) ∞ volume := by ring
              _ = lpNorm (w (s + σ)) ∞ volume := by
                  rw [← Real.rpow_add hσ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
          rwa [hcancel] at h2
        exact ⟨hwm.2.1, hw6_Y, hwm.2.2, hwt_Y, hv_top, hv_lp⟩
      obtain ⟨hfree6_m, hfree6_le, hfreet_m, hfreet_le⟩ :=
        hHeat_6top η (w s) hη_pos hws6_mem
      have hfree_sum : lpNorm (heatFlow η (w s)) 6 volume +
          η ^ (1 / 4 : ℝ) * lpNorm (heatFlow η (w s)) ∞ volume ≤ C₀ * K := by
        have h1 : lpNorm (heatFlow η (w s)) 6 volume ≤ C_heat * (C_sob * K) :=
          hfree6_le.trans (mul_le_mul_of_nonneg_left hws6_K hC_heat.le)
        have h2a := mul_le_mul_of_nonneg_left hfreet_le (Real.rpow_nonneg hη_pos.le (1 / 4 : ℝ))
        have hcancel : η ^ (1 / 4 : ℝ) * (C_heat * η ^ (-(1 / 4 : ℝ)) * lpNorm (w s) 6 volume) =
            C_heat * lpNorm (w s) 6 volume := by
          calc η ^ (1 / 4 : ℝ) * (C_heat * η ^ (-(1 / 4 : ℝ)) * lpNorm (w s) 6 volume)
              = C_heat * (η ^ (1 / 4 : ℝ) * η ^ (-(1 / 4 : ℝ))) * lpNorm (w s) 6 volume := by ring
            _ = C_heat * lpNorm (w s) 6 volume := by
                rw [← Real.rpow_add hη_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        rw [hcancel] at h2a
        have h2 : η ^ (1 / 4 : ℝ) * lpNorm (heatFlow η (w s)) ∞ volume ≤ C_heat * (C_sob * K) :=
          h2a.trans (mul_le_mul_of_nonneg_left hws6_K hC_heat.le)
        have hCK_nn : 0 ≤ C_sob * K := by positivity
        dsimp only [C₀]
        nlinarith
      obtain ⟨hww6_m, hww6_b⟩ := duhamel_quadratic_L6 hOseen_mink hC36 hO36 hη_pos hη.2 hY hw_sm_η
        fun σ hσ => ⟨(hσ_bounds σ hσ).1, (hσ_bounds σ hσ).2.1⟩
      obtain ⟨hwwt_m, hwwt_b⟩ := duhamel_quadratic_Ltop hOseen_mink hC6t hO6t hη_pos hη.2 hY hw_sm_η
        fun σ hσ => ⟨(hσ_bounds σ hσ).1, (hσ_bounds σ hσ).2.1,
          (hσ_bounds σ hσ).2.2.1, (hσ_bounds σ hσ).2.2.2.1⟩
      obtain ⟨hwv6_m, hwv6_b⟩ := duhamel_mixed_L6 hOseen_mink hC66 hO66 hη_pos hη.2 ha₀0 hY
        hw_sm_η hv_sm_η fun σ hσ => by
          obtain ⟨hw6_m, hw6_Y, _, _, hvt_m, hvt_a⟩ := hσ_bounds σ hσ
          obtain ⟨hpm, hple⟩ := memLp_mul_L6_Ltop hw6_m hvt_m
          refine ⟨hw6_m.aestronglyMeasurable, hvt_m.aestronglyMeasurable, hpm, ?_⟩
          calc lpNorm (fun x => ‖w (s + σ) x‖ * ‖v (s + σ) x‖) 6 volume
              ≤ Y * a₀ := hple.trans (mul_le_mul hw6_Y hvt_a (lpNorm_nonneg) hY)
            _ = a₀ * Y := mul_comm _ _
      obtain ⟨hvw6_m, hvw6_b⟩ := duhamel_mixed_L6 hOseen_mink hC66 hO66 hη_pos hη.2 ha₀0 hY
        hv_sm_η hw_sm_η fun σ hσ => by
          obtain ⟨hw6_m, hw6_Y, _, _, hvt_m, hvt_a⟩ := hσ_bounds σ hσ
          obtain ⟨hpm, hple⟩ := memLp_mul_Ltop_L6 hvt_m hw6_m
          exact ⟨hvt_m.aestronglyMeasurable, hw6_m.aestronglyMeasurable, hpm,
            hple.trans (mul_le_mul hvt_a hw6_Y (lpNorm_nonneg) ha₀0)⟩
      obtain ⟨hwvt_m, hwvt_b⟩ := duhamel_mixed_Ltop hOseen_mink hCtt hOtt hη_pos hη.2 ha₀0 hY
        hw_sm_η hv_sm_η fun σ hσ => by
          obtain ⟨_, _, hwt_m, hwt_Y, hvt_m, hvt_a⟩ := hσ_bounds σ hσ
          obtain ⟨hpm, hple⟩ := memLp_mul_Ltop_Ltop hwt_m hvt_m
          have hYσ : 0 ≤ Y * σ ^ (-(1 / 4 : ℝ)) :=
            mul_nonneg hY (Real.rpow_nonneg hσ.1.le _)
          refine ⟨hwt_m.aestronglyMeasurable, hvt_m.aestronglyMeasurable, hpm, ?_⟩
          calc lpNorm (fun x => ‖w (s + σ) x‖ * ‖v (s + σ) x‖) ∞ volume
              ≤ (Y * σ ^ (-(1 / 4 : ℝ))) * a₀ :=
                hple.trans (mul_le_mul hwt_Y hvt_a (lpNorm_nonneg) hYσ)
            _ = a₀ * Y * σ ^ (-(1 / 4 : ℝ)) := by ring
      obtain ⟨hvwt_m, hvwt_b⟩ := duhamel_mixed_Ltop hOseen_mink hCtt hOtt hη_pos hη.2 ha₀0 hY
        hv_sm_η hw_sm_η fun σ hσ => by
          obtain ⟨_, _, hwt_m, hwt_Y, hvt_m, hvt_a⟩ := hσ_bounds σ hσ
          obtain ⟨hpm, hple⟩ := memLp_mul_Ltop_Ltop hvt_m hwt_m
          refine ⟨hvt_m.aestronglyMeasurable, hwt_m.aestronglyMeasurable, hpm, ?_⟩
          calc lpNorm (fun x => ‖v (s + σ) x‖ * ‖w (s + σ) x‖) ∞ volume
              ≤ a₀ * (Y * σ ^ (-(1 / 4 : ℝ))) :=
                hple.trans (mul_le_mul hvt_a hwt_Y (lpNorm_nonneg) ha₀0)
            _ = a₀ * Y * σ ^ (-(1 / 4 : ℝ)) := by ring
      have hduh_fn : w (s + η) = heatFlow η (w s) -
          (duhamelTerm w w s η + duhamelTerm w v s η + duhamelTerm v w s η) := by
        ext x i
        exact congrArg (fun z : Space => z i) (hDuh_eq s η hη_pos (hsub_η.trans hsub₁) x)
      have htri6 : lpNorm (w (s + η)) 6 volume ≤
          lpNorm (heatFlow η (w s)) 6 volume +
          lpNorm (duhamelTerm w w s η) 6 volume +
          lpNorm (duhamelTerm w v s η) 6 volume +
          lpNorm (duhamelTerm v w s η) 6 volume := by
        rw [hduh_fn]
        have h1 := lpNorm_sub_le (g := duhamelTerm w w s η + duhamelTerm w v s η +
          duhamelTerm v w s η) hfree6_m (by norm_num)
        have h2 := lpNorm_add_le (g := duhamelTerm v w s η) (hww6_m.add hwv6_m) (by norm_num)
        have h3 := lpNorm_add_le (g := duhamelTerm w v s η) hww6_m (by norm_num)
        linarith
      have htrit : η ^ (1 / 4 : ℝ) * lpNorm (w (s + η)) ∞ volume ≤
          η ^ (1 / 4 : ℝ) * lpNorm (heatFlow η (w s)) ∞ volume +
          η ^ (1 / 4 : ℝ) * lpNorm (duhamelTerm w w s η) ∞ volume +
          η ^ (1 / 4 : ℝ) * lpNorm (duhamelTerm w v s η) ∞ volume +
          η ^ (1 / 4 : ℝ) * lpNorm (duhamelTerm v w s η) ∞ volume := by
        rw [hduh_fn]
        have h1 := lpNorm_sub_le (g := duhamelTerm w w s η + duhamelTerm w v s η +
          duhamelTerm v w s η) hfreet_m le_top
        have h2 := lpNorm_add_le (g := duhamelTerm v w s η) (hwwt_m.add hwvt_m) le_top
        have h3 := lpNorm_add_le (g := duhamelTerm w v s η) hwwt_m le_top
        have htot : lpNorm (heatFlow η (w s) -
            (duhamelTerm w w s η + duhamelTerm w v s η + duhamelTerm v w s η)) ∞ volume ≤
            lpNorm (heatFlow η (w s)) ∞ volume +
            lpNorm (duhamelTerm w w s η) ∞ volume +
            lpNorm (duhamelTerm w v s η) ∞ volume +
            lpNorm (duhamelTerm v w s η) ∞ volume := by linarith
        have hm := mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hη_pos.le (1 / 4 : ℝ))
        linarith
      dsimp only [f, C₁, C₂]
      linarith [htri6, htrit, hfree_sum, hww6_b, hwwt_b, hwv6_b, hvw6_b, hwvt_b, hvwt_b]
  have hboot_res := hboot hh₁_pos.le hK ha₀0 ha₀1 hh₁_le hf_cont hf0 hstep
  intro η hη
  have hη_Icc : s + η ∈ Icc s (s + h₁) := ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hwm := hw_mem (s + η) hη_Icc
  have hwh_cont : Continuous (w (s + η)) :=
    (contDiff_slice_of_smooth hflow.velocity (hsub₁ hη_Icc).2).continuous.sub
      (contDiff_slice_of_smooth hmild.1 (hsub₁ hη_Icc).1).continuous
  refine ⟨hwm.2.1, hwm.2.2, hboot_res η hη, fun x => ?_⟩
  have hpt : ‖w (s + η) x‖ ≤ lpNorm (w (s + η)) ∞ volume :=
    norm_le_lpNorm_top_of_continuous hwh_cont hwm.2.2 x
  have hmult := mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg hη.1 (1 / 4 : ℝ))
  have hb := hboot_res η hη
  dsimp only [f] at hb
  linarith [lpNorm_nonneg (f := w (s + η)) (p := 6) (μ := volume)]

/-- Equations `(2.4)` and `(2.5)` combined for every `u, v, p, J, a₀, M, s, K` with `w = u - v`,
including `L³(B₂(k))` and `L³(unitCube k)` stability for all `0 ≤ h ≤ c K^{-4}`. -/
theorem regular_time_smooth_and_stability
    (hSob : Sobolev3D) (hHeat : HeatSemigroup3D)
    (hOseen : OseenPropagator3D) (hDuh : DuhamelDifference) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ (u v : Velocity) (p : Pressure) (J : Set ℝ) (a₀ M s K : ℝ),
        ClassicalFlow u p J → smallMild v a₀ → 0 ≤ a₀ → a₀ ≤ 1 → 0 ≤ M →
        let w := u - v
        (∀ t ∈ Ioc (-1 : ℝ) 0 ∩ J,
          Integrable (fun x => ‖w t x‖ ^ 2) volume ∧ energy (w t) univ ≤ M) →
        -(7 / 8 : ℝ) ≤ s → s < 0 → 2 ≤ K →
        Integrable (fun x => gradSq (w s) x) volume →
        Real.sqrt (∫ x, gradSq (w s) x) ≤ K →
        (∀ h : ℝ, 0 < h → h ≤ c * K ^ (-4 : ℝ) → Icc s (s + h) ⊆ Ioc (-1) 0 ∩ J →
          MemLp (w (s + h)) 6 volume ∧ MemLp (w (s + h)) ∞ volume ∧
          lpNorm (w (s + h)) 6 volume + h ^ (1 / 4 : ℝ) * lpNorm (w (s + h)) ∞ volume ≤ C * K ∧
          ∀ x : Space, h ^ (1 / 4 : ℝ) * ‖w (s + h) x‖ ≤ C * K) ∧
        (∀ h : ℝ, 0 ≤ h → h ≤ c * K ^ (-4 : ℝ) → Icc s (s + h) ⊆ Ioc (-1) 0 ∩ J →
          ∀ k : Site,
            MemLp (w (s + h) - w s) 3 (volume.restrict (ball (point k) 2)) ∧
            lpNorm (w (s + h) - w s) 3 (volume.restrict (ball (point k) 2)) ≤
              C * K ^ 2 * h ^ (1 / 4 : ℝ) ∧
            IntegrableOn (fun x => ‖w (s + h) x - w s x‖ ^ 3) (ball (point k) 2) volume ∧
            cubeMass (w (s + h) - w s) (ball (point k) 2) ≤
              (C * K ^ 2 * h ^ (1 / 4 : ℝ)) ^ 3 ∧
            MemLp (w (s + h) - w s) 3 (volume.restrict (unitCube k)) ∧
            lpNorm (w (s + h) - w s) 3 (volume.restrict (unitCube k)) ≤
              C * K ^ 2 * h ^ (1 / 4 : ℝ)) := by
  obtain ⟨c, C_sm, hc_pos, hc_le1, hC_sm, h24_main⟩ :=
    regular_time_smooth hSob hHeat hOseen hDuh
  obtain ⟨C_sob, hC_sob, hSob_fn⟩ := hSob
  obtain ⟨C_heat, hC_heat, hHeat_6top, hHeat_diff⟩ := hHeat
  obtain ⟨hOseen_step, hOseen_mink⟩ := hOseen
  obtain ⟨C66, hC66, hO66⟩ := hOseen_step 6 6 (by norm_num) le_rfl
  obtain ⟨C33, hC33, hO33⟩ := hOseen_step 3 3 (by norm_num) le_rfl
  let V_ball : ℝ := (volume.real (ball (0 : Space) 2)) ^ (1 / 6 : ℝ)
  have hV_nn : 0 ≤ V_ball := Real.rpow_nonneg measureReal_nonneg _
  let C_cont : ℝ :=
    (C_heat * (1 + C_heat) * C_sob) ^ (1 / 2 : ℝ) +
    2 * C33 * C_sm ^ 2 +
    4 * V_ball * C66 * C_sm
  let C_all : ℝ := max C_sm (C_cont + 1)
  have hC_all_pos : 0 < C_all := lt_of_lt_of_le hC_sm (le_max_left _ _)
  refine ⟨c, C_all, hc_pos, hc_le1, hC_all_pos, ?_⟩
  intro u v p J a₀ M s K hflow hmild ha₀0 ha₀1 hM w hw_en hs_lo hs_hi hK hw_gi hw_gl
  obtain ⟨hDuh_eq, _⟩ := hDuh u v p J a₀ hflow hmild
  refine ⟨?_, ?_⟩
  · intro h hh_pos hh_le hsub
    obtain ⟨hm6, hmtop, hbound, hpt⟩ :=
      h24_main u v p J a₀ M s K h hflow hmild ha₀0 ha₀1 hM hw_en hs_lo hs_hi hK hw_gi hw_gl
        hh_pos hh_le hsub h ⟨hh_pos.le, le_rfl⟩
    have hC_le : C_sm * K ≤ C_all * K :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    exact ⟨hm6, hmtop, hbound.trans hC_le, fun x => (hpt x).trans hC_le⟩
  · intro h hh_nn hh_le hsub k
    rcases eq_or_lt_of_le hh_nn with rfl | hh_pos
    · have hs0 : s + 0 = s := add_zero s
      have hzero : w (s + 0) - w s = 0 := by rw [hs0, sub_self]
      have hm0 : MemLp (w (s + 0) - w s) 3 (volume.restrict (ball (point k) 2)) := by
        rw [hzero]
        exact MemLp.zero
      obtain ⟨hint0, hcm0⟩ := integrableOn_cube_of_memLp_three hm0
      obtain ⟨hm0_q, _⟩ := restrict_L3_unitCube_of_ball hm0
      have hlp0 : lpNorm (w (s + 0) - w s) 3 (volume.restrict (ball (point k) 2)) = 0 := by
        rw [hzero]
        simp
      have hlp0_q : lpNorm (w (s + 0) - w s) 3 (volume.restrict (unitCube k)) = 0 := by
        rw [hzero]
        simp
      rw [Real.zero_rpow (by norm_num), mul_zero]
      refine ⟨hm0, by linarith, hint0, ?_, hm0_q, by linarith⟩
      rw [hcm0, hlp0]
    · have h_est := h24_main u v p J a₀ M s K h hflow hmild ha₀0 ha₀1 hM hw_en
        hs_lo hs_hi hK hw_gi hw_gl hh_pos hh_le hsub
      have hs_mem : s ∈ Icc s (s + h) := ⟨le_rfl, by linarith⟩
      have hws_cd : ContDiff ℝ ∞ (w s) :=
        (contDiff_slice_of_smooth hflow.velocity (hsub hs_mem).2).sub
          (contDiff_slice_of_smooth hmild.1 (hsub hs_mem).1)
      obtain ⟨hws6_mem, hws6_le⟩ :=
        hSob_fn (w s) hws_cd (hw_en s (hsub hs_mem)).1 hw_gi
      have hws6_K : lpNorm (w s) 6 volume ≤ C_sob * K :=
        hws6_le.trans (mul_le_mul_of_nonneg_left hw_gl hC_sob.le)
      -- (a) Free difference `(S(h) - 1) w(s)`
      obtain ⟨hdiff2_m, hdiff2_le⟩ :=
        hHeat_diff h (w s) hh_pos hws_cd (hw_en s (hsub hs_mem)).1 hw_gi
      have hdiff2_K : lpNorm (heatFlow h (w s) - w s) 2 volume ≤
          C_heat * h ^ (1 / 2 : ℝ) * K :=
        hdiff2_le.trans (mul_le_mul_of_nonneg_left hw_gl (by positivity))
      obtain ⟨hfree6_m, hfree6_le, _, _⟩ := hHeat_6top h (w s) hh_pos hws6_mem
      have hdiff6_m : MemLp (heatFlow h (w s) - w s) 6 volume := hfree6_m.sub hws6_mem
      have hdiff6_K : lpNorm (heatFlow h (w s) - w s) 6 volume ≤
          (1 + C_heat) * C_sob * K := by
        have h1 := lpNorm_sub_le (g := w s) hfree6_m (by norm_num)
        have h2 : lpNorm (heatFlow h (w s)) 6 volume ≤ C_heat * (C_sob * K) :=
          hfree6_le.trans (mul_le_mul_of_nonneg_left hws6_K hC_heat.le)
        linarith
      obtain ⟨hdiff3_m, hdiff3_le⟩ := interp_L2_L6_to_L3 hdiff2_m hdiff6_m
      obtain ⟨hdiff3_loc_m, hdiff3_loc_le⟩ := restrict_L3_ball hdiff3_m k
      have hK_sq : K ≤ K ^ 2 := by nlinarith
      have hfree_loc_bound : lpNorm (heatFlow h (w s) - w s) 3
          (volume.restrict (ball (point k) 2)) ≤
          (C_heat * (1 + C_heat) * C_sob) ^ (1 / 2 : ℝ) * K ^ 2 * h ^ (1 / 4 : ℝ) := by
        have hprod : (lpNorm (heatFlow h (w s) - w s) 2 volume) ^ (1 / 2 : ℝ) *
            (lpNorm (heatFlow h (w s) - w s) 6 volume) ^ (1 / 2 : ℝ) ≤
            (C_heat * h ^ (1 / 2 : ℝ) * K) ^ (1 / 2 : ℝ) *
              ((1 + C_heat) * C_sob * K) ^ (1 / 2 : ℝ) :=
          mul_le_mul
            (Real.rpow_le_rpow (lpNorm_nonneg) hdiff2_K (by norm_num))
            (Real.rpow_le_rpow (lpNorm_nonneg) hdiff6_K (by norm_num))
            (Real.rpow_nonneg (lpNorm_nonneg) _) (by positivity)
        have hrew : (C_heat * h ^ (1 / 2 : ℝ) * K) ^ (1 / 2 : ℝ) *
            ((1 + C_heat) * C_sob * K) ^ (1 / 2 : ℝ) =
            (C_heat * (1 + C_heat) * C_sob) ^ (1 / 2 : ℝ) * K * h ^ (1 / 4 : ℝ) := by
          have hK_nn : 0 ≤ K := by linarith
          have hh_nn' : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh_pos.le _
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          have h_in : (C_heat * h ^ (1 / 2 : ℝ) * K) * ((1 + C_heat) * C_sob * K) =
              (C_heat * (1 + C_heat) * C_sob) * (K ^ 2 * h ^ (1 / 2 : ℝ)) := by ring
          rw [h_in, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (sq_nonneg K) hh_nn',
            ← Real.rpow_natCast K 2, ← Real.rpow_mul hK_nn, ← Real.rpow_mul hh_pos.le,
            show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
            show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
          ring
        calc lpNorm (heatFlow h (w s) - w s) 3 (volume.restrict (ball (point k) 2))
            ≤ (C_heat * (1 + C_heat) * C_sob) ^ (1 / 2 : ℝ) * K * h ^ (1 / 4 : ℝ) :=
              hdiff3_loc_le.trans (hdiff3_le.trans (hprod.trans_eq hrew))
          _ ≤ (C_heat * (1 + C_heat) * C_sob) ^ (1 / 2 : ℝ) * K ^ 2 * h ^ (1 / 4 : ℝ) := by
              gcongr
      -- (b) Quadratic term `duhamelTerm w w s h`
      have hw_sm_h : smooth w univ (Icc s (s + h)) :=
        (hflow.velocity.mono (prod_mono (fun t ht => (hsub ht).2) Subset.rfl)).sub
          (hmild.1.mono (prod_mono (fun t ht => (hsub ht).1) Subset.rfl))
      have hv_sm_h : smooth v univ (Icc s (s + h)) :=
        hmild.1.mono (prod_mono (fun t ht => (hsub ht).1) Subset.rfl)
      have hw6_on_h : ∀ σ ∈ Ioo 0 h,
          MemLp (w (s + σ)) 6 volume ∧ lpNorm (w (s + σ)) 6 volume ≤ C_sm * K := by
        intro σ hσ
        obtain ⟨hm6, _, hsm_σ, _⟩ := h_est σ ⟨hσ.1.le, hσ.2.le⟩
        have hnn : 0 ≤ σ ^ (1 / 4 : ℝ) * lpNorm (w (s + σ)) ∞ volume :=
          mul_nonneg (Real.rpow_nonneg hσ.1.le _) (lpNorm_nonneg)
        exact ⟨hm6, by linarith⟩
      obtain ⟨hww3_m, hww3_le⟩ :=
        duhamel_quadratic_L3 (Y := C_sm * K) hOseen_mink hC33 hO33 hh_pos
          (by positivity) hw_sm_h hw6_on_h
      obtain ⟨hww3_loc_m, hww3_loc_le⟩ := restrict_L3_ball hww3_m k
      have hh_le_one : h ≤ 1 := by
        have hK4 : K ^ (-4 : ℝ) ≤ 1 :=
          (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)).trans_eq
            (Real.one_rpow _)
        calc h ≤ c * K ^ (-4 : ℝ) := hh_le
          _ ≤ 1 * 1 := mul_le_mul hc_le1 hK4 (Real.rpow_nonneg (by linarith) _) zero_le_one
          _ = 1 := one_mul 1
      have hh12_le_14 : h ^ (1 / 2 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le_one (by norm_num)
      have hww_loc_bound : lpNorm (duhamelTerm w w s h) 3
          (volume.restrict (ball (point k) 2)) ≤
          2 * C33 * C_sm ^ 2 * K ^ 2 * h ^ (1 / 4 : ℝ) := by
        calc lpNorm (duhamelTerm w w s h) 3 (volume.restrict (ball (point k) 2))
            ≤ 2 * C33 * (C_sm * K) ^ 2 * h ^ (1 / 2 : ℝ) := hww3_loc_le.trans hww3_le
          _ ≤ 2 * C33 * (C_sm * K) ^ 2 * h ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hh12_le_14 (by positivity)
          _ = 2 * C33 * C_sm ^ 2 * K ^ 2 * h ^ (1 / 4 : ℝ) := by ring
      -- (c) Mixed terms `duhamelTerm w v s h` and `duhamelTerm v w s h`
      obtain ⟨hwv6_m, hwv6_le⟩ :=
        duhamel_mixed_L6 (Y := C_sm * K) hOseen_mink hC66 hO66 hh_pos le_rfl ha₀0 (by positivity)
          hw_sm_h hv_sm_h fun σ hσ => by
            obtain ⟨hw6_m, hw6_le⟩ := hw6_on_h σ hσ
            have hσ_Icc : s + σ ∈ Icc s (s + h) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
            have hvm_s : AEStronglyMeasurable (v (s + σ)) volume :=
              (contDiff_slice_of_smooth hmild.1 (hsub hσ_Icc).1).continuous.aestronglyMeasurable
            obtain ⟨hvt_m, hvt_a⟩ := memLp_top_of_bdd hvm_s ha₀0 (hmild.2.1 (s + σ) (hsub hσ_Icc).1)
            obtain ⟨hpm, hple⟩ := memLp_mul_L6_Ltop hw6_m hvt_m
            refine ⟨hw6_m.aestronglyMeasurable, hvm_s, hpm, ?_⟩
            calc lpNorm (fun x => ‖w (s + σ) x‖ * ‖v (s + σ) x‖) 6 volume
                ≤ (C_sm * K) * a₀ :=
                  hple.trans (mul_le_mul hw6_le hvt_a (lpNorm_nonneg) (by positivity))
              _ = a₀ * (C_sm * K) := mul_comm _ _
      obtain ⟨hvw6_m, hvw6_le⟩ :=
        duhamel_mixed_L6 (Y := C_sm * K) hOseen_mink hC66 hO66 hh_pos le_rfl ha₀0 (by positivity)
          hv_sm_h hw_sm_h fun σ hσ => by
            obtain ⟨hw6_m, hw6_le⟩ := hw6_on_h σ hσ
            have hσ_Icc : s + σ ∈ Icc s (s + h) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
            have hvm_s : AEStronglyMeasurable (v (s + σ)) volume :=
              (contDiff_slice_of_smooth hmild.1 (hsub hσ_Icc).1).continuous.aestronglyMeasurable
            obtain ⟨hvt_m, hvt_a⟩ := memLp_top_of_bdd hvm_s ha₀0 (hmild.2.1 (s + σ) (hsub hσ_Icc).1)
            obtain ⟨hpm, hple⟩ := memLp_mul_Ltop_L6 hvt_m hw6_m
            exact ⟨hvm_s, hw6_m.aestronglyMeasurable, hpm,
              hple.trans (mul_le_mul hvt_a hw6_le (lpNorm_nonneg) ha₀0)⟩
      obtain ⟨hwv3_loc_m, hwv3_loc_le⟩ := restrict_L6_to_L3_ball hwv6_m k
      obtain ⟨hvw3_loc_m, hvw3_loc_le⟩ := restrict_L6_to_L3_ball hvw6_m k
      have haK_scale : a₀ * h ^ (1 / 2 : ℝ) * (C_sm * K) ≤
          C_sm * K ^ 2 * h ^ (1 / 4 : ℝ) := by
        calc a₀ * h ^ (1 / 2 : ℝ) * (C_sm * K)
            = C_sm * ((a₀ * K) * h ^ (1 / 2 : ℝ)) := by ring
          _ ≤ C_sm * ((1 * K ^ 2) * h ^ (1 / 4 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hC_sm.le
              have h1 : a₀ * K ≤ 1 * K ^ 2 := mul_le_mul ha₀1 hK_sq (by linarith) zero_le_one
              exact mul_le_mul h1 hh12_le_14 (Real.rpow_nonneg hh_pos.le _) (by positivity)
          _ = C_sm * K ^ 2 * h ^ (1 / 4 : ℝ) := by ring
      have hwv_loc_bound : lpNorm (duhamelTerm w v s h) 3
          (volume.restrict (ball (point k) 2)) ≤
          2 * V_ball * C66 * C_sm * K ^ 2 * h ^ (1 / 4 : ℝ) := by
        calc lpNorm (duhamelTerm w v s h) 3 (volume.restrict (ball (point k) 2))
            ≤ V_ball * (2 * C66 * a₀ * h ^ (1 / 2 : ℝ) * (C_sm * K)) :=
              hwv3_loc_le.trans (mul_le_mul_of_nonneg_left hwv6_le hV_nn)
          _ = (2 * V_ball * C66) * (a₀ * h ^ (1 / 2 : ℝ) * (C_sm * K)) := by ring
          _ ≤ (2 * V_ball * C66) * (C_sm * K ^ 2 * h ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left haK_scale (by positivity)
          _ = 2 * V_ball * C66 * C_sm * K ^ 2 * h ^ (1 / 4 : ℝ) := by ring
      have hvw_loc_bound : lpNorm (duhamelTerm v w s h) 3
          (volume.restrict (ball (point k) 2)) ≤
          2 * V_ball * C66 * C_sm * K ^ 2 * h ^ (1 / 4 : ℝ) := by
        calc lpNorm (duhamelTerm v w s h) 3 (volume.restrict (ball (point k) 2))
            ≤ V_ball * (2 * C66 * a₀ * h ^ (1 / 2 : ℝ) * (C_sm * K)) :=
              hvw3_loc_le.trans (mul_le_mul_of_nonneg_left hvw6_le hV_nn)
          _ = (2 * V_ball * C66) * (a₀ * h ^ (1 / 2 : ℝ) * (C_sm * K)) := by ring
          _ ≤ (2 * V_ball * C66) * (C_sm * K ^ 2 * h ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left haK_scale (by positivity)
          _ = 2 * V_ball * C66 * C_sm * K ^ 2 * h ^ (1 / 4 : ℝ) := by ring
      -- (d) Combine via Duhamel difference identity
      have hduh_diff : w (s + h) - w s = (heatFlow h (w s) - w s) -
          (duhamelTerm w w s h + duhamelTerm w v s h + duhamelTerm v w s h) := by
        ext x i
        have hx := congrArg (fun z : Space => z i) (hDuh_eq s h hh_pos hsub x)
        change (w (s + h) x) i = (heatFlow h (w s) x -
          (duhamelTerm w w s h x + duhamelTerm w v s h x + duhamelTerm v w s h x)) i at hx
        simp only [Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply] at hx ⊢
        linarith
      have htot_loc_m : MemLp (w (s + h) - w s) 3 (volume.restrict (ball (point k) 2)) := by
        rw [hduh_diff]
        exact hdiff3_loc_m.sub ((hww3_loc_m.add hwv3_loc_m).add hvw3_loc_m)
      have htot_loc_le : lpNorm (w (s + h) - w s) 3 (volume.restrict (ball (point k) 2)) ≤
          C_all * K ^ 2 * h ^ (1 / 4 : ℝ) := by
        rw [hduh_diff]
        have h1 := lpNorm_sub_le (g := duhamelTerm w w s h + duhamelTerm w v s h +
          duhamelTerm v w s h) hdiff3_loc_m (by norm_num)
        have h2 := lpNorm_add_le (g := duhamelTerm v w s h)
          (hww3_loc_m.add hwv3_loc_m) (by norm_num)
        have h3 := lpNorm_add_le (g := duhamelTerm w v s h) hww3_loc_m (by norm_num)
        have hsum_le : lpNorm ((heatFlow h (w s) - w s) -
            (duhamelTerm w w s h + duhamelTerm w v s h + duhamelTerm v w s h)) 3
            (volume.restrict (ball (point k) 2)) ≤
            C_cont * K ^ 2 * h ^ (1 / 4 : ℝ) := by
          dsimp only [C_cont]
          linarith [h1, h2, h3, hfree_loc_bound, hww_loc_bound, hwv_loc_bound, hvw_loc_bound]
        have hC_le : C_cont ≤ C_all := by
          dsimp only [C_all]
          linarith [le_max_right C_sm (C_cont + 1)]
        have hK2h_nn : 0 ≤ K ^ 2 * h ^ (1 / 4 : ℝ) :=
          mul_nonneg (sq_nonneg K) (Real.rpow_nonneg hh_pos.le _)
        exact hsum_le.trans (by nlinarith)
      obtain ⟨hint_cube, hcm_eq⟩ := integrableOn_cube_of_memLp_three htot_loc_m
      obtain ⟨hm_q, hle_q⟩ := restrict_L3_unitCube_of_ball htot_loc_m
      refine ⟨htot_loc_m, htot_loc_le, hint_cube, ?_, hm_q, hle_q.trans htot_loc_le⟩
      rw [hcm_eq]
      exact pow_le_pow_left₀ (lpNorm_nonneg) htot_loc_le 3

/-! ## Spatial derivative bounds on `[s + d/2, s + d]` via `InteriorEstimate` -/

/-- General-order spatial derivative bounds on `[s + d/2, s + d]`:
for `0 < d ≤ c K^{-4}` with `[s, s + d] ⊆ (-1, 0] ∩ J`, `(2.4)` bounds `‖u‖ ≤ C d^{-1/2}`
on `[s + d/4, s + d]`, and applying `InteriorEstimate` on backward cylinders of radius
`√d / 4` bounds `jet u j t x ≤ C_j d^{-(j + 1)/2}` on `[s + d/2, s + d]` for every `j : ℕ`. -/
theorem regular_interval_jet_all
    (hSob : Sobolev3D) (hHeat : HeatSemigroup3D)
    (hOseen : OseenPropagator3D) (hDuh : DuhamelDifference)
    (hInt : InteriorEstimate) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ j : ℕ, ∃ C_j : ℝ, 0 < C_j ∧
        ∀ (u v : Velocity) (p : Pressure) (J : Set ℝ) (a₀ M s K d : ℝ),
          ClassicalFlow u p J → smallMild v a₀ → 0 ≤ a₀ → a₀ ≤ 1 → 0 ≤ M →
          let w := u - v
          (∀ t ∈ Ioc (-1 : ℝ) 0 ∩ J,
            Integrable (fun x => ‖w t x‖ ^ 2) volume ∧ energy (w t) univ ≤ M) →
          -(7 / 8 : ℝ) ≤ s → s < 0 → 2 ≤ K →
          Integrable (fun x => gradSq (w s) x) volume →
          Real.sqrt (∫ x, gradSq (w s) x) ≤ K →
          0 < d → d ≤ c * K ^ (-4 : ℝ) → Icc s (s + d) ⊆ Ioc (-1) 0 ∩ J →
          ∀ t ∈ Icc (s + d / 2) (s + d), ∀ x : Space,
            jet u j t x ≤ C_j * d ^ (-(((j : ℝ) + 1) / 2)) := by
  obtain ⟨c, C_sm, hc_pos, hc_le1, hC_sm, hreg⟩ :=
    regular_time_smooth hSob hHeat hOseen hDuh
  let A₀ : ℝ := (1 + 2 * c ^ (1 / 4 : ℝ) * C_sm) / 4
  have hA₀_pos : 0 < A₀ := by positivity
  refine ⟨c, hc_pos, hc_le1, fun j => ?_⟩
  obtain ⟨C_int, hC_int, hInt_j⟩ := hInt A₀ hA₀_pos j
  refine ⟨(4 : ℝ) ^ (j + 1) * C_int, by positivity, ?_⟩
  intro u v p J a₀ M s K d hflow hmild ha₀0 ha₀1 hM w hw_en hs_lo hs_hi hK hw_gi hw_gl
    hd_pos hd_le hsub t ht x
  have h24_d := hreg u v p J a₀ M s K d hflow hmild ha₀0 ha₀1 hM hw_en hs_lo hs_hi hK
    hw_gi hw_gl hd_pos hd_le hsub
  have hu_cyl_bdd : ∀ τ' ∈ Icc (s + d / 4) (s + d), ∀ y : Space,
      ‖u τ' y‖ ≤ 4 * A₀ * d ^ (-(1 / 2 : ℝ)) := by
    intro τ' hτ' y
    let h := τ' - s
    have hh_lo : d / 4 ≤ h := by linarith [hτ'.1]
    have hh_hi : h ≤ d := by linarith [hτ'.2]
    have hh_pos : 0 < h := by linarith
    have hw_pt := (h24_d h ⟨hh_pos.le, hh_hi⟩).2.2.2 y
    have hs_h_eq : s + h = τ' := by dsimp only [h]; ring
    rw [hs_h_eq] at hw_pt
    have hK_le : K ≤ c ^ (1 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ)) := by
      have hK_pos : 0 < K := by linarith
      have hd14 : d ^ (1 / 4 : ℝ) ≤ c ^ (1 / 4 : ℝ) * K ^ (-1 : ℝ) := by
        calc d ^ (1 / 4 : ℝ)
            ≤ (c * K ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hd_pos.le hd_le (by norm_num)
          _ = c ^ (1 / 4 : ℝ) * (K ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.mul_rpow hc_pos.le (Real.rpow_nonneg hK_pos.le _)
          _ = c ^ (1 / 4 : ℝ) * K ^ (-1 : ℝ) := by
              rw [← Real.rpow_mul hK_pos.le]
              norm_num
      have hmult := mul_le_mul_of_nonneg_left hd14
        (mul_nonneg hK_pos.le (Real.rpow_nonneg hd_pos.le (-(1 / 4 : ℝ))))
      have hL : K * d ^ (-(1 / 4 : ℝ)) * d ^ (1 / 4 : ℝ) = K := by
        calc K * d ^ (-(1 / 4 : ℝ)) * d ^ (1 / 4 : ℝ)
            = K * (d ^ (-(1 / 4 : ℝ)) * d ^ (1 / 4 : ℝ)) := by ring
          _ = K := by rw [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hR : K * d ^ (-(1 / 4 : ℝ)) * (c ^ (1 / 4 : ℝ) * K ^ (-1 : ℝ)) =
          c ^ (1 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ)) := by
        calc K * d ^ (-(1 / 4 : ℝ)) * (c ^ (1 / 4 : ℝ) * K ^ (-1 : ℝ))
            = c ^ (1 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ)) * (K * K ^ (-1 : ℝ)) := by ring
          _ = c ^ (1 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ)) := by
              rw [Real.rpow_neg_one, mul_inv_cancel₀ hK_pos.ne', mul_one]
      rwa [hL, hR] at hmult
    have hh_m14 : h ^ (-(1 / 4 : ℝ)) ≤ 2 * d ^ (-(1 / 4 : ℝ)) := by
      have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have h1 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
            ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      calc h ^ (-(1 / 4 : ℝ))
          ≤ (d / 4) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hh_lo (by norm_num)
        _ = (d / 4) ^ (-((1 / 4 : ℝ))) := rfl
        _ = (4 / d) ^ (1 / 4 : ℝ) := by
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        _ = (4 : ℝ) ^ (1 / 4 : ℝ) / d ^ (1 / 4 : ℝ) :=
            Real.div_rpow (by norm_num) hd_pos.le _
        _ = (4 : ℝ) ^ (1 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ)) := by
            rw [Real.rpow_neg hd_pos.le, div_eq_mul_inv]
        _ ≤ 2 * d ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hd_pos.le _)
    have hw_y : ‖w τ' y‖ ≤ 2 * c ^ (1 / 4 : ℝ) * C_sm * d ^ (-(1 / 2 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hw_pt (Real.rpow_nonneg hh_pos.le (-(1 / 4 : ℝ)))
      have hcancel : h ^ (-(1 / 4 : ℝ)) * (h ^ (1 / 4 : ℝ) * ‖w τ' y‖) = ‖w τ' y‖ := by
        calc h ^ (-(1 / 4 : ℝ)) * (h ^ (1 / 4 : ℝ) * ‖w τ' y‖)
            = (h ^ (-(1 / 4 : ℝ)) * h ^ (1 / 4 : ℝ)) * ‖w τ' y‖ := by ring
          _ = ‖w τ' y‖ := by rw [← Real.rpow_add hh_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [hcancel] at h1
      calc ‖w τ' y‖
          ≤ h ^ (-(1 / 4 : ℝ)) * (C_sm * K) := h1
        _ ≤ (2 * d ^ (-(1 / 4 : ℝ))) * (C_sm * (c ^ (1 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul hh_m14 (mul_le_mul_of_nonneg_left hK_le hC_sm.le)
              (by positivity) (by positivity)
        _ = 2 * c ^ (1 / 4 : ℝ) * C_sm * (d ^ (-(1 / 4 : ℝ)) * d ^ (-(1 / 4 : ℝ))) := by ring
        _ = 2 * c ^ (1 / 4 : ℝ) * C_sm * d ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hd_pos]
            norm_num
    have hd_le_one : d ≤ 1 := by
      have hK4 : K ^ (-4 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)).trans_eq
          (Real.one_rpow _)
      calc d ≤ c * K ^ (-4 : ℝ) := hd_le
        _ ≤ 1 * 1 := mul_le_mul hc_le1 hK4 (Real.rpow_nonneg (by linarith) _) zero_le_one
        _ = 1 := one_mul 1
    have hv_y : ‖v τ' y‖ ≤ d ^ (-(1 / 2 : ℝ)) := by
      have hτ'_mem : τ' ∈ Ioc (-1) 0 := (hsub ⟨by linarith [hτ'.1], hτ'.2⟩).1
      have h1 : (1 : ℝ) ≤ d ^ (-(1 / 2 : ℝ)) := by
        calc (1 : ℝ) = (1 : ℝ) ^ (-(1 / 2 : ℝ)) := (Real.one_rpow _).symm
          _ ≤ d ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hd_pos hd_le_one (by norm_num)
      exact (hmild.2.1 τ' hτ'_mem y).trans (ha₀1.trans h1)
    have hu_eq : u τ' y = v τ' y + w τ' y := by simp [w]
    rw [hu_eq]
    calc ‖v τ' y + w τ' y‖
        ≤ ‖v τ' y‖ + ‖w τ' y‖ := norm_add_le _ _
      _ ≤ d ^ (-(1 / 2 : ℝ)) + 2 * c ^ (1 / 4 : ℝ) * C_sm * d ^ (-(1 / 2 : ℝ)) :=
          add_le_add hv_y hw_y
      _ = 4 * A₀ * d ^ (-(1 / 2 : ℝ)) := by
          dsimp only [A₀]
          ring
  let r : ℝ := Real.sqrt d / 4
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_sq : r ^ 2 = d / 16 := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt hd_pos.le]
    norm_num
  have hcyl_Icc : Icc (t - r ^ 2) t ⊆ J := by
    intro τ' hτ'
    refine (hsub ⟨?_, hτ'.2.trans ht.2⟩).2
    rw [hr_sq] at hτ'
    linarith [hτ'.1, ht.1]
  have hsol_loc : Solution u p (ball x r) (Ioc (t - r ^ 2) t) := by
    refine Solution.mono hflow.toSolution (subset_univ _)
      (Ioc_subset_Icc_self.trans hcyl_Icc) ?_
    rw [interior_Ioc, ← interior_Icc]
    exact interior_mono hcyl_Icc
  have hspeed_loc : ∀ τ' ∈ Ioc (t - r ^ 2) t, ∀ y ∈ ball x r, ‖u τ' y‖ ≤ A₀ / r := by
    intro τ' hτ' y _
    have hτ'_in : τ' ∈ Icc (s + d / 4) (s + d) := by
      rw [hr_sq] at hτ'
      exact ⟨by linarith [hτ'.1, ht.1], hτ'.2.trans ht.2⟩
    calc ‖u τ' y‖ ≤ 4 * A₀ * d ^ (-(1 / 2 : ℝ)) := hu_cyl_bdd τ' hτ'_in y
      _ = A₀ / r := by
          dsimp only [r]
          rw [Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow]
          field_simp [(Real.sqrt_pos.2 hd_pos).ne']
  have ht_half : t ∈ Ioc (t - (r / 2) ^ 2) t := ⟨by nlinarith [hr_pos], le_rfl⟩
  have hx_half : x ∈ ball x (r / 2) := mem_ball_self (half_pos hr_pos)
  have hjet := hInt_j x t r hr_pos u p hsol_loc hspeed_loc t ht_half x hx_half
  calc jet u j t x
      ≤ C_int / r ^ (j + 1) := hjet
    _ = (4 : ℝ) ^ (j + 1) * C_int * d ^ (-(((j : ℝ) + 1) / 2)) := by
        dsimp only [r]
        rw [div_pow, div_div_eq_mul_div, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (d ^ (1 / 2 : ℝ)) (j + 1),
          ← Real.rpow_mul hd_pos.le, Real.rpow_neg hd_pos.le, div_eq_mul_inv]
        push_cast
        rw [show (1 / 2 : ℝ) * ((j : ℝ) + 1) = ((j : ℝ) + 1) / 2 by ring]
        ring

/-- Unified usable regular-interval theorem for every `v, w` (`u = v + w`) combining `(2.4)`,
`(2.5)` in `L³(B₂(k))` and `L³(unitCube k)`, and the `j = 0, 1, 2` spatial derivative bounds
(`‖u‖`, `√gradSq u`, `jet u 1`, `jet u 2`) on `[s + d/2, s + d]`. -/
theorem regular_interval_derivatives
    (hSob : Sobolev3D) (hHeat : HeatSemigroup3D)
    (hOseen : OseenPropagator3D) (hDuh : DuhamelDifference)
    (hInt : InteriorEstimate) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ (u v : Velocity) (p : Pressure) (J : Set ℝ) (a₀ M s K d : ℝ),
        ClassicalFlow u p J → smallMild v a₀ → 0 ≤ a₀ → a₀ ≤ 1 → 0 ≤ M →
        let w := u - v
        (∀ t ∈ Ioc (-1 : ℝ) 0 ∩ J,
          Integrable (fun x => ‖w t x‖ ^ 2) volume ∧ energy (w t) univ ≤ M) →
        -(7 / 8 : ℝ) ≤ s → s < 0 → 2 ≤ K →
        Integrable (fun x => gradSq (w s) x) volume →
        Real.sqrt (∫ x, gradSq (w s) x) ≤ K →
        0 < d → d ≤ c * K ^ (-4 : ℝ) → Icc s (s + d) ⊆ Ioc (-1) 0 ∩ J →
        (∀ t ∈ Icc (s + d / 2) (s + d), ∀ x : Space,
          ‖u t x‖ ≤ C * d ^ (-(1 / 2 : ℝ)) ∧
          jet u 1 t x ≤ C * d ^ (-(1 : ℝ)) ∧
          Real.sqrt (gradSq (u t) x) ≤ C * d ^ (-(1 : ℝ)) ∧
          jet u 2 t x ≤ C * d ^ (-(3 / 2 : ℝ)) ∧
          ‖u t x‖ + Real.sqrt (gradSq (u t) x) + jet u 2 t x ≤
            3 * C * d ^ (-(3 / 2 : ℝ))) ∧
        (∀ h ∈ Icc 0 d, ∀ k : Site,
          MemLp (w (s + h) - w s) 3 (volume.restrict (ball (point k) 2)) ∧
          lpNorm (w (s + h) - w s) 3 (volume.restrict (ball (point k) 2)) ≤
            C * K ^ 2 * h ^ (1 / 4 : ℝ) ∧
          MemLp (w (s + h) - w s) 3 (volume.restrict (unitCube k)) ∧
          lpNorm (w (s + h) - w s) 3 (volume.restrict (unitCube k)) ≤
            C * K ^ 2 * h ^ (1 / 4 : ℝ)) := by
  obtain ⟨c₁, C_reg, hc₁_pos, hc₁_le1, hC_reg, hreg⟩ :=
    regular_time_smooth_and_stability hSob hHeat hOseen hDuh
  obtain ⟨c₂, hc₂_pos, hc₂_le1, hjet_all⟩ :=
    regular_interval_jet_all hSob hHeat hOseen hDuh hInt
  obtain ⟨C₀, hC₀, hjet0⟩ := hjet_all 0
  obtain ⟨C₁, hC₁, hjet1⟩ := hjet_all 1
  obtain ⟨C₂, hC₂, hjet2⟩ := hjet_all 2
  let c : ℝ := min c₁ c₂
  let C : ℝ := max C_reg (max C₀ (max (Real.sqrt 3 * C₁) C₂))
  have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
  have hc_le1 : c ≤ 1 := (min_le_left _ _).trans hc₁_le1
  have hC_pos : 0 < C := lt_of_lt_of_le hC_reg (le_max_left _ _)
  refine ⟨c, C, hc_pos, hc_le1, hC_pos, ?_⟩
  intro u v p J a₀ M s K d hflow hmild ha₀0 ha₀1 hM w hw_en hs_lo hs_hi hK hw_gi hw_gl
    hd_pos hd_le hsub
  have hd_le1 : d ≤ c₁ * K ^ (-4 : ℝ) :=
    hd_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by linarith) _))
  have hd_le2 : d ≤ c₂ * K ^ (-4 : ℝ) :=
    hd_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by linarith) _))
  have hd_le_one : d ≤ 1 := by
    have hK4 : K ^ (-4 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)).trans_eq
        (Real.one_rpow _)
    calc d ≤ c * K ^ (-4 : ℝ) := hd_le
      _ ≤ 1 * 1 := mul_le_mul hc_le1 hK4 (Real.rpow_nonneg (by linarith) _) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨fun t ht x => ?_, fun h hh k => ?_⟩
  · have hj0 := hjet0 u v p J a₀ M s K d hflow hmild ha₀0 ha₀1 hM hw_en hs_lo hs_hi hK
      hw_gi hw_gl hd_pos hd_le2 hsub t ht x
    have hj1 := hjet1 u v p J a₀ M s K d hflow hmild ha₀0 ha₀1 hM hw_en hs_lo hs_hi hK
      hw_gi hw_gl hd_pos hd_le2 hsub t ht x
    have hj2 := hjet2 u v p J a₀ M s K d hflow hmild ha₀0 ha₀1 hM hw_en hs_lo hs_hi hK
      hw_gi hw_gl hd_pos hd_le2 hsub t ht x
    simp only [Nat.cast_zero, zero_add, jet_zero_eq] at hj0
    simp only [Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at hj1
    simp only [Nat.cast_ofNat, show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num] at hj2
    have hC₀_le : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC₁_sqrt_le : Real.sqrt 3 * C₁ ≤ C :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hC₁_le : C₁ ≤ C := by
      have h1 : 1 * C₁ ≤ Real.sqrt 3 * C₁ := by
        refine mul_le_mul_of_nonneg_right ?_ hC₁.le
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hC₂_le : C₂ ≤ C :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hb0 : ‖u t x‖ ≤ C * d ^ (-(1 / 2 : ℝ)) :=
      hj0.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hd_pos.le _))
    have hb1 : jet u 1 t x ≤ C * d ^ (-(1 : ℝ)) :=
      hj1.trans (mul_le_mul_of_nonneg_right hC₁_le (Real.rpow_nonneg hd_pos.le _))
    have hb1_g : Real.sqrt (gradSq (u t) x) ≤ C * d ^ (-(1 : ℝ)) := by
      calc Real.sqrt (gradSq (u t) x)
          ≤ Real.sqrt 3 * jet u 1 t x := sqrt_gradSq_le_jet_one u t x
        _ ≤ Real.sqrt 3 * (C₁ * d ^ (-(1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hj1 (Real.sqrt_nonneg _)
        _ = (Real.sqrt 3 * C₁) * d ^ (-(1 : ℝ)) := by ring
        _ ≤ C * d ^ (-(1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hC₁_sqrt_le (Real.rpow_nonneg hd_pos.le _)
    have hb2 : jet u 2 t x ≤ C * d ^ (-(3 / 2 : ℝ)) :=
      hj2.trans (mul_le_mul_of_nonneg_right hC₂_le (Real.rpow_nonneg hd_pos.le _))
    have hd_m1 : d ^ (-(1 / 2 : ℝ)) ≤ d ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_one (by norm_num)
    have hd_m2 : d ^ (-(1 : ℝ)) ≤ d ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_one (by norm_num)
    refine ⟨hb0, hb1, hb1_g, hb2, ?_⟩
    nlinarith [hb0, hb1_g, hb2, hC_pos, hd_m1, hd_m2]
  · have hsub_h : Icc s (s + h) ⊆ Ioc (-1) 0 ∩ J :=
      fun τ hτ => hsub ⟨hτ.1, hτ.2.trans (by linarith [hh.2])⟩
    have h25 := (hreg u v p J a₀ M s K hflow hmild ha₀0 ha₀1 hM hw_en hs_lo hs_hi hK
      hw_gi hw_gl).2 h hh.1 (hh.2.trans hd_le1) hsub_h k
    have hC_le : C_reg ≤ C := le_max_left _ _
    have hfac : C_reg * K ^ 2 * h ^ (1 / 4 : ℝ) ≤ C * K ^ 2 * h ^ (1 / 4 : ℝ) := by
      have : 0 ≤ K ^ 2 * h ^ (1 / 4 : ℝ) :=
        mul_nonneg (sq_nonneg K) (Real.rpow_nonneg hh.1 _)
      nlinarith
    exact ⟨h25.1, h25.2.1.trans hfac, h25.2.2.2.2.1, h25.2.2.2.2.2.trans hfac⟩

/-! ## Regular time selection in `[-3/4, -5/8]` and the initial margin for `start` (`s_*`) -/

/-- Pure measure-theoretic selection of a regular time `s ∈ [-3/4, -5/8]` with
`‖∇w(s)‖₂ ≤ 3 √M` (and `3 √M ≥ 2` for `M ≥ 2`) from the spacetime gradient integral of `w`. -/
theorem select_regular_time {w : Velocity} {M : ℝ} (hM : 2 ≤ M)
    (hw_int : IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2)
      (Ioc (-1) 0 ×ˢ univ) volume)
    (hw_bound : (∫ s in Ioc (-1 : ℝ) 0, ∫ x : Space, gradSq (w s) x) ≤ M) :
    ∃ s ∈ Icc (-(3 / 4 : ℝ)) (-(5 / 8 : ℝ)),
      Integrable (fun x : Space => gradSq (w s) x) volume ∧
      Real.sqrt (∫ x : Space, gradSq (w s) x) ≤ 3 * Real.sqrt M ∧
      2 ≤ 3 * Real.sqrt M := by
  have h3M : 2 ≤ 3 * Real.sqrt M := by
    have h1 : (1 : ℝ) ≤ Real.sqrt M := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hgrad_nn : ∀ t : ℝ, ∀ x : Space, 0 ≤ gradSq (w t) x :=
    fun t x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hw_prod : Integrable (fun z : ℝ × Space => gradSq (w z.1) z.2)
      ((volume.restrict (Ioc (-1 : ℝ) 0)).prod (volume : Measure Space)) := by
    have h := hw_int
    rw [IntegrableOn, Measure.volume_eq_prod ℝ Space, ← Measure.prod_restrict,
      Measure.restrict_univ] at h
    exact h
  obtain ⟨hae_slice, hint_norm⟩ := (integrable_prod_iff hw_prod.aestronglyMeasurable).1 hw_prod
  have hint_g : IntegrableOn (fun s : ℝ => ∫ x : Space, gradSq (w s) x)
      (Ioc (-1 : ℝ) 0) volume := by
    refine hint_norm.congr (ae_of_all _ fun s => ?_)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact Real.norm_of_nonneg (hgrad_nn s x)
  let I₀ : Set ℝ := Icc (-(3 / 4 : ℝ)) (-(5 / 8 : ℝ))
  have hI₀_sub : I₀ ⊆ Ioc (-1 : ℝ) 0 :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hae_I₀ : ∀ᵐ s ∂(volume.restrict I₀),
      Integrable (fun x : Space => gradSq (w s) x) volume :=
    ae_mono (Measure.restrict_mono hI₀_sub le_rfl) hae_slice
  have hint_I₀ : IntegrableOn (fun s : ℝ => ∫ x : Space, gradSq (w s) x) I₀ volume :=
    hint_g.mono_set hI₀_sub
  by_contra hnone
  have hae_gt : ∀ᵐ s ∂(volume.restrict I₀),
      9 * M ≤ ∫ x : Space, gradSq (w s) x := by
    filter_upwards [hae_I₀, ae_restrict_mem measurableSet_Icc] with s hs_int hs_mem
    by_contra hlt
    replace hlt : (∫ x : Space, gradSq (w s) x) < 9 * M := lt_of_not_ge hlt
    have hsq : Real.sqrt (∫ x : Space, gradSq (w s) x) ≤ 3 * Real.sqrt M := by
      calc Real.sqrt (∫ x : Space, gradSq (w s) x)
          ≤ Real.sqrt (9 * M) := Real.sqrt_le_sqrt hlt.le
        _ = Real.sqrt 9 * Real.sqrt M := Real.sqrt_mul (by norm_num) M
        _ = 3 * Real.sqrt M := by norm_num
    exact hnone ⟨s, hs_mem, hs_int, hsq, h3M⟩
  have hconst_int : IntegrableOn (fun _ : ℝ => 9 * M) I₀ volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hlow : (9 / 8 : ℝ) * M ≤ ∫ s in I₀, ∫ x : Space, gradSq (w s) x := by
    have h1 := setIntegral_mono_ae_restrict hconst_int hint_I₀ hae_gt
    have hvol : volume.real I₀ = 1 / 8 := by
      dsimp only [I₀]
      rw [Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    rw [setIntegral_const, smul_eq_mul, hvol] at h1
    linarith
  have hI₀_ae : I₀ ≤ᵐ[volume] Ioc (-1 : ℝ) 0 :=
    ae_of_all volume fun s hs => hI₀_sub hs
  have hhigh : (∫ s in I₀, ∫ x : Space, gradSq (w s) x) ≤ M := by
    refine (setIntegral_mono_set hint_g ?_ hI₀_ae).trans hw_bound
    exact ae_of_all _ fun s => integral_nonneg fun x => hgrad_nn s x
  linarith

/-- Initial regular interval `[start - τ, start + τ]` and time margins for `start` (`s_*` in
Section 2), stated for every explicit `(v, w)` splitting `w = u - v` with `smallMild v a₀`
(`0 ≤ a₀ ≤ 1`) and energy control on `w`. Works on any slab `J` containing `[-3/4, -1/2]`
(in particular both `Icc (-1) 0` and `Ico (-1) 0`). -/
theorem initial_regular_margin_for_vw
    (hSob : Sobolev3D) (hHeat : HeatSemigroup3D)
    (hOseen : OseenPropagator3D) (hDuh : DuhamelDifference)
    (hInt : InteriorEstimate) :
    ∃ c' C : ℝ, 0 < c' ∧ c' ≤ 1 / 81 ∧ 0 < C ∧
      ∀ (u v : Velocity) (p : Pressure) (J : Set ℝ) (a₀ M : ℝ),
        2 ≤ M → 0 ≤ a₀ → a₀ ≤ 1 →
        Icc (-(3 / 4 : ℝ)) (-(1 / 2 : ℝ)) ⊆ J →
        ClassicalFlow u p J → smallMild v a₀ →
        let w := u - v
        IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2)
          (Ioc (-1) 0 ×ˢ univ) volume →
        (∀ t ∈ Ioc (-1 : ℝ) 0 ∩ J,
          Integrable (fun x => ‖w t x‖ ^ 2) volume ∧
          energy (w t) univ + (∫ s in Ioc (-1 : ℝ) 0, ∫ x, gradSq (w s) x) ≤ M) →
        let d := c' * M ^ (-2 : ℝ)
        let τ := d / 4
        ∃ start : ℝ,
          -(3 / 4 : ℝ) ≤ start - τ ∧
          -(3 / 4 : ℝ) ≤ start ∧
          start + τ ≤ -(9 / 16 : ℝ) ∧
          (∀ P : ℝ, 4 ≤ P → start ≤ -(1 / 2 : ℝ) - 1 / (4 * P)) ∧
          Icc (start - τ) (start + τ) ⊆ J ∧
          (∀ t ∈ Icc (start - τ) (start + τ), ∀ x : Space,
            ‖u t x‖ ≤ C * M ∧
            jet u 1 t x ≤ C * M ^ 2 ∧
            Real.sqrt (gradSq (u t) x) ≤ C * M ^ 2 ∧
            jet u 2 t x ≤ C * M ^ 3 ∧
            ‖u t x‖ + Real.sqrt (gradSq (u t) x) + jet u 2 t x ≤ C * M ^ 3) := by
  obtain ⟨c, C₀, hc_pos, hc_le1, hC₀_pos, hderivs⟩ :=
    regular_interval_derivatives hSob hHeat hOseen hDuh hInt
  let c' : ℝ := c / 81
  have hc'_pos : 0 < c' := by dsimp only [c']; positivity
  have hc'_le : c' ≤ 1 / 81 := by dsimp only [c']; linarith
  let C : ℝ := 3 * C₀ * c' ^ (-(3 / 2 : ℝ))
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨c', C, hc'_pos, hc'_le, hC_pos, ?_⟩
  intro u v p J a₀ M hM ha₀0 ha₀1 hJ_sub hflow hmild w hw_gint hw_en d τ
  have hM_pos : 0 < M := by linarith
  have hgrad_tot : (∫ s in Ioc (-1 : ℝ) 0, ∫ x, gradSq (w s) x) ≤ M := by
    have hhalf := (hw_en (-(1 / 2 : ℝ)) ⟨⟨by norm_num, by norm_num⟩,hJ_sub ⟨by norm_num,le_rfl⟩⟩).2
    have hen_nn : 0 ≤ energy (w (-(1 / 2 : ℝ))) univ :=
      setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => sq_nonneg _)
    linarith
  obtain ⟨s, hs_mem, hs_int, hs_K, hK_ge2⟩ := select_regular_time hM hw_gint hgrad_tot
  let K : ℝ := 3 * Real.sqrt M
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_eq_cK : d = c * K ^ (-4 : ℝ) := by
    dsimp only [d, c', K]
    have hsq_pos : 0 < Real.sqrt M := Real.sqrt_pos.2 hM_pos
    rw [Real.mul_rpow (by norm_num) hsq_pos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hM_pos.le]
    norm_num
    ring
  have hd_small : d ≤ 1 / 324 := by
    dsimp only [d]
    have hM_m2 : M ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hM (by norm_num)
    have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
    rw [h2] at hM_m2
    calc c' * M ^ (-2 : ℝ) ≤ (1 / 81 : ℝ) * (1 / 4) :=
          mul_le_mul hc'_le hM_m2 (Real.rpow_nonneg hM_pos.le _) (by norm_num)
      _ = 1 / 324 := by norm_num
  let start : ℝ := s + 3 * d / 4
  have hs_lo : -(3 / 4 : ℝ) ≤ start - τ := by
    dsimp only [start, τ]
    linarith [hs_mem.1]
  have hs_lo2 : -(3 / 4 : ℝ) ≤ start := by
    dsimp only [start]
    linarith [hs_mem.1, hd_pos]
  have hs_hi : start + τ ≤ -(9 / 16 : ℝ) := by
    dsimp only [start, τ]
    linarith [hs_mem.2, hd_small]
  have hs_margin : ∀ P : ℝ, 4 ≤ P → start ≤ -(1 / 2 : ℝ) - 1 / (4 * P) := by
    intro P hP
    have hP_inv : 1 / (4 * P) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
    linarith
  have hsub_sd : Icc s (s + d) ⊆ Ioc (-1) 0 ∩ J := by
    intro t ht
    have ht_J : t ∈ Icc (-(3 / 4 : ℝ)) (-(1 / 2 : ℝ)) :=
      ⟨hs_mem.1.trans ht.1, ht.2.trans (by linarith [hs_mem.2, hd_small])⟩
    exact ⟨⟨by linarith [ht_J.1], by linarith [ht_J.2]⟩, hJ_sub ht_J⟩
  have hsub_tau : Icc (start - τ) (start + τ) = Icc (s + d / 2) (s + d) := by
    dsimp only [start, τ]
    congr 1 <;> ring
  have hIcc_J : Icc (start - τ) (start + τ) ⊆ J := by
    rw [hsub_tau]
    exact fun t ht => (hsub_sd ⟨by linarith [ht.1], ht.2⟩).2
  have hw_en_J : ∀ t ∈ Ioc (-1 : ℝ) 0 ∩ J,
      Integrable (fun x => ‖w t x‖ ^ 2) volume ∧ energy (w t) univ ≤ M := by
    intro t ht
    obtain ⟨hi, hle⟩ := hw_en t ht
    have hgnn : 0 ≤ ∫ s in Ioc (-1 : ℝ) 0, ∫ x, gradSq (w s) x :=
      setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun _ =>
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact ⟨hi, by linarith⟩
  have hreg_d := (hderivs u v p J a₀ M s K d hflow hmild ha₀0 ha₀1 hM_pos.le hw_en_J
    (by linarith [hs_mem.1]) (by linarith [hs_mem.2]) hK_ge2 hs_int hs_K
    hd_pos hd_eq_cK.le hsub_sd).1
  refine ⟨start, hs_lo, hs_lo2, hs_hi, hs_margin, hIcc_J, fun t ht x => ?_⟩
  rw [hsub_tau] at ht
  obtain ⟨hb0, hb1, hb1g, hb2, hbsum⟩ := hreg_d t ht x
  have hc'_le1 : c' ≤ 1 := by linarith
  have hd_m12 : d ^ (-(1 / 2 : ℝ)) = c' ^ (-(1 / 2 : ℝ)) * M := by
    dsimp only [d]
    rw [Real.mul_rpow hc'_pos.le (Real.rpow_nonneg hM_pos.le _),
      ← Real.rpow_mul hM_pos.le]
    norm_num
  have hd_m1 : d ^ (-(1 : ℝ)) = c' ^ (-(1 : ℝ)) * M ^ 2 := by
    dsimp only [d]
    rw [Real.mul_rpow hc'_pos.le (Real.rpow_nonneg hM_pos.le _),
      ← Real.rpow_mul hM_pos.le, show (-2 : ℝ) * -(1 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hd_m32 : d ^ (-(3 / 2 : ℝ)) = c' ^ (-(3 / 2 : ℝ)) * M ^ 3 := by
    dsimp only [d]
    rw [Real.mul_rpow hc'_pos.le (Real.rpow_nonneg hM_pos.le _),
      ← Real.rpow_mul hM_pos.le, show (-2 : ℝ) * -(3 / 2 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hc_12_32 : c' ^ (-(1 / 2 : ℝ)) ≤ c' ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hc'_pos hc'_le1 (by norm_num)
  have hc_1_32 : c' ^ (-(1 : ℝ)) ≤ c' ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hc'_pos hc'_le1 (by norm_num)
  have hC0_le_C : ∀ α : ℝ, α ≤ c' ^ (-(3 / 2 : ℝ)) → C₀ * α ≤ C := by
    intro α hα
    calc C₀ * α ≤ C₀ * c' ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hα hC₀_pos.le
      _ ≤ 3 * C₀ * c' ^ (-(3 / 2 : ℝ)) := by
          have : 0 ≤ C₀ * c' ^ (-(3 / 2 : ℝ)) := by positivity
          linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_m12, ← mul_assoc] at hb0
    exact hb0.trans (mul_le_mul_of_nonneg_right (hC0_le_C _ hc_12_32) hM_pos.le)
  · rw [hd_m1, ← mul_assoc] at hb1
    exact hb1.trans (mul_le_mul_of_nonneg_right (hC0_le_C _ hc_1_32) (sq_nonneg M))
  · rw [hd_m1, ← mul_assoc] at hb1g
    exact hb1g.trans (mul_le_mul_of_nonneg_right (hC0_le_C _ hc_1_32) (sq_nonneg M))
  · rw [hd_m32, ← mul_assoc] at hb2
    exact hb2.trans (mul_le_mul_of_nonneg_right (hC0_le_C _ le_rfl) (by positivity))
  · rw [hd_m32] at hbsum
    exact hbsum.trans_eq (by dsimp only [C]; ring)

/-- Direct corollary of `initial_regular_margin_for_vw` phrased directly in terms of
`splitEnergy u a₀ M` from `CriticalFlow.Epoch`. -/
theorem initial_regular_margin
    (hSob : Sobolev3D) (hHeat : HeatSemigroup3D)
    (hOseen : OseenPropagator3D) (hDuh : DuhamelDifference)
    (hInt : InteriorEstimate) :
    ∃ c' C : ℝ, 0 < c' ∧ c' ≤ 1 / 81 ∧ 0 < C ∧
      ∀ (u : Velocity) (p : Pressure) (J : Set ℝ) (a₀ M : ℝ),
        2 ≤ M → 0 ≤ a₀ → a₀ ≤ 1 →
        Icc (-(3 / 4 : ℝ)) (-(1 / 2 : ℝ)) ⊆ J →
        ClassicalFlow u p J → splitEnergy u a₀ M →
        let τ := (c' / 4) * M ^ (-2 : ℝ)
        ∃ start : ℝ,
          -(3 / 4 : ℝ) ≤ start - τ ∧
          -(3 / 4 : ℝ) ≤ start ∧
          start + τ ≤ -(9 / 16 : ℝ) ∧
          (∀ P : ℝ, 4 ≤ P → start ≤ -(1 / 2 : ℝ) - 1 / (4 * P)) ∧
          Icc (start - τ) (start + τ) ⊆ J ∧
          (∀ t ∈ Icc (start - τ) (start + τ), ∀ x : Space,
            ‖u t x‖ ≤ C * M ∧
            jet u 1 t x ≤ C * M ^ 2 ∧
            Real.sqrt (gradSq (u t) x) ≤ C * M ^ 2 ∧
            jet u 2 t x ≤ C * M ^ 3 ∧
            ‖u t x‖ + Real.sqrt (gradSq (u t) x) + jet u 2 t x ≤ C * M ^ 3) := by
  obtain ⟨c', C, hc'_pos, hc'_le, hC_pos, hmain⟩ :=
    initial_regular_margin_for_vw hSob hHeat hOseen hDuh hInt
  refine ⟨c', C, hc'_pos, hc'_le, hC_pos, ?_⟩
  intro u p J a₀ M hM ha₀0 ha₀1 hJ_sub hflow ⟨v, hmild, hw_gint, hw_en⟩
  have h := hmain u v p J a₀ M hM ha₀0 ha₀1 hJ_sub hflow hmild hw_gint (fun t ht => hw_en t ht.1)
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

/-! ## Layer tail reduction and local threshold excess stability -/

/-- Measurability of the half-open unit lattice cube `unitCube k`. -/
theorem measurableSet_unitCube (k : Site) : MeasurableSet (unitCube k) := by
  have h1 : unitCube k = ⋂ i : Fin 3,
      (fun x : Space => x i - point k i) ⁻¹' Ico (-(1 / 2 : ℝ)) (1 / 2) := by
    ext x
    simp [unitCube]
  rw [h1]
  exact MeasurableSet.iInter fun i =>
    ((by fun_prop : Measurable fun x : Space => x i - point k i) measurableSet_Ico)

/-- Layer / Markov reduction (`H ≤ M³ / a` when `‖f‖₃ ≤ M`):
for any measurable vector field `f` with integrable `‖f ·‖³` and any threshold `a > 0`,
`tailEnergy f a` is integrable and bounded by `cubeMass f univ / a`. -/
theorem tailEnergy_le_of_cubeMass {f : Space → Space} {a : ℝ}
    (hf_meas : Measurable f) (ha : 0 < a)
    (hf_int : Integrable (fun x : Space => ‖f x‖ ^ 3) volume) :
    IntegrableOn (fun x : Space => ‖f x‖ ^ 2) {x : Space | a < ‖f x‖} volume ∧
      tailEnergy f a ≤ cubeMass f univ / a := by
  let S : Set Space := {x : Space | a < ‖f x‖}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf_meas.norm
  have hpt : ∀ x ∈ S, ‖f x‖ ^ 2 ≤ ‖f x‖ ^ 3 / a := by
    intro x hx
    rw [le_div_iff₀ ha]
    have hx_pos : a < ‖f x‖ := hx
    nlinarith [sq_nonneg ‖f x‖]
  have hint_dom : IntegrableOn (fun x : Space => ‖f x‖ ^ 3 / a) S volume :=
    (hf_int.div_const a).integrableOn
  have hint_sq : IntegrableOn (fun x : Space => ‖f x‖ ^ 2) S volume := by
    refine hint_dom.mono'
      (((continuous_pow 2).measurable.comp hf_meas.norm).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem hS_meas fun x hx => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x hx
  refine ⟨hint_sq, ?_⟩
  have h1 : (∫ x in S, ‖f x‖ ^ 2) ≤ ∫ x in S, ‖f x‖ ^ 3 / a :=
    setIntegral_mono_on hint_sq hint_dom hS_meas hpt
  have h2 : (∫ x in S, ‖f x‖ ^ 3 / a) = (∫ x in S, ‖f x‖ ^ 3) / a :=
    integral_div a _
  have h3 : (∫ x in S, ‖f x‖ ^ 3) ≤ ∫ x in (univ : Set Space), ‖f x‖ ^ 3 :=
    setIntegral_mono_set hf_int.integrableOn
      (ae_of_all _ fun x => by positivity)
      (ae_of_all _ fun _ _ => trivial)
  unfold tailEnergy energy cubeMass
  exact h1.trans (h2.trans_le (div_le_div_of_nonneg_right h3 ha.le))

/-- Stability of the local velocity excess `(‖u‖ - b)_+` in `L³(unitCube k)` across `[s, s + d]`
from `(2.5)` when `2 a₀ ≤ b / 2`:
`‖(‖u(s)‖ - b)_+‖_{L³(Q)} - ‖w(s+h) - w(s)‖_{L³(B₂(k))} ≤ ‖(‖u(s+h)‖ - b/2)_+‖_{L³(Q)}`. -/
theorem local_excess_stability {u0 u1 v0 v1 : Space → Space} {k : Site} {a₀ b : ℝ}
    (hu0 : Continuous u0) (hu1 : Continuous u1)
    (ha₀ : 0 ≤ a₀) (hab : 2 * a₀ ≤ b / 2)
    (hv0 : ∀ x : Space, ‖v0 x‖ ≤ a₀) (hv1 : ∀ x : Space, ‖v1 x‖ ≤ a₀)
    (hw_diff : MemLp ((u1 - v1) - (u0 - v0)) 3 (volume.restrict (ball (point k) 2))) :
    let Q := unitCube k
    let μQ := volume.restrict Q
    MemLp (fun x => max (‖u0 x‖ - b) 0) 3 μQ ∧
      MemLp (fun x => max (‖u1 x‖ - b / 2) 0) 3 μQ ∧
      lpNorm (fun x => max (‖u0 x‖ - b) 0) 3 μQ -
          lpNorm ((u1 - v1) - (u0 - v0)) 3 (volume.restrict (ball (point k) 2)) ≤
        lpNorm (fun x => max (‖u1 x‖ - b / 2) 0) 3 μQ := by
  intro Q μQ
  have hQ_sub_cb : Q ⊆ closedBall (point k) 2 :=
    (unitCube_subset_ball_two k).trans ball_subset_closedBall
  have hQ_meas : MeasurableSet Q := measurableSet_unitCube k
  have hfin : IsFiniteMeasure μQ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (unitCube_subset_ball_two k)) measure_ball_lt_top
  obtain ⟨B0, hB0⟩ :=
    (isCompact_closedBall (point k) 2).exists_bound_of_continuousOn hu0.continuousOn
  obtain ⟨B1, hB1⟩ :=
    (isCompact_closedBall (point k) 2).exists_bound_of_continuousOn hu1.continuousOn
  have hb_nn : 0 ≤ b := by linarith
  have hm_e0 : MemLp (fun x => max (‖u0 x‖ - b) 0) 3 μQ := by
    refine memLp_of_bounded (a := 0) (b := max B0 0) ?_ ?_ 3
    · refine ae_restrict_of_forall_mem hQ_meas fun x hx => ⟨le_max_right _ _, ?_⟩
      exact max_le ((sub_le_self _ hb_nn).trans ((hB0 x (hQ_sub_cb hx)).trans (le_max_left _ _)))
        (le_max_right _ _)
    · exact ((hu0.norm.sub continuous_const).max continuous_const).aestronglyMeasurable
  have hm_e1 : MemLp (fun x => max (‖u1 x‖ - b / 2) 0) 3 μQ := by
    refine memLp_of_bounded (a := 0) (b := max B1 0) ?_ ?_ 3
    · refine ae_restrict_of_forall_mem hQ_meas fun x hx => ⟨le_max_right _ _, ?_⟩
      exact max_le ((sub_le_self _ (by linarith)).trans
        ((hB1 x (hQ_sub_cb hx)).trans (le_max_left _ _))) (le_max_right _ _)
    · exact ((hu1.norm.sub continuous_const).max continuous_const).aestronglyMeasurable
  obtain ⟨hw_Q_m, hw_Q_le⟩ := restrict_L3_unitCube_of_ball hw_diff
  have hpt : ∀ x : Space,
      ‖max (‖u0 x‖ - b) 0‖ ≤
        max (‖u1 x‖ - b / 2) 0 + ‖((u1 - v1) - (u0 - v0)) x‖ := by
    intro x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (add_nonneg (le_max_right _ _) (norm_nonneg _))
    have hid : u0 x = u1 x + v0 x - v1 x - ((u1 - v1) - (u0 - v0)) x := by
      simp only [Pi.sub_apply]
      abel
    have hnorm : ‖u0 x‖ ≤ ‖u1 x‖ + ‖v0 x‖ + ‖v1 x‖ + ‖((u1 - v1) - (u0 - v0)) x‖ := by
      calc ‖u0 x‖
          = ‖(u1 x + v0 x - v1 x) - ((u1 - v1) - (u0 - v0)) x‖ := by rw [← hid]
        _ ≤ ‖u1 x + v0 x - v1 x‖ + ‖((u1 - v1) - (u0 - v0)) x‖ := norm_sub_le _ _
        _ ≤ ‖u1 x + v0 x‖ + ‖v1 x‖ + ‖((u1 - v1) - (u0 - v0)) x‖ := by
            linarith [norm_sub_le (u1 x + v0 x) (v1 x)]
        _ ≤ ‖u1 x‖ + ‖v0 x‖ + ‖v1 x‖ + ‖((u1 - v1) - (u0 - v0)) x‖ := by
            linarith [norm_add_le (u1 x) (v0 x)]
    have h1 : ‖u0 x‖ - b ≤ (‖u1 x‖ - b / 2) + ‖((u1 - v1) - (u0 - v0)) x‖ := by
      linarith [hv0 x, hv1 x, hab, hnorm]
    linarith [h1, le_max_left (‖u1 x‖ - b / 2) 0]
  have hm_sum : MemLp ((fun x => max (‖u1 x‖ - b / 2) 0) +
      (fun x => ‖((u1 - v1) - (u0 - v0)) x‖)) 3 μQ :=
    hm_e1.add hw_Q_m.norm
  have hmono : lpNorm (fun x => max (‖u0 x‖ - b) 0) 3 μQ ≤
      lpNorm ((fun x => max (‖u1 x‖ - b / 2) 0) +
        (fun x => ‖((u1 - v1) - (u0 - v0)) x‖)) 3 μQ :=
    lpNorm_mono_real hm_sum hpt
  have hadd := lpNorm_add_le (g := fun x => ‖((u1 - v1) - (u0 - v0)) x‖) hm_e1 (by norm_num)
  rw [lpNorm_norm hw_Q_m.aestronglyMeasurable] at hadd
  change lpNorm ((u1 - v1) - (u0 - v0)) 3 μQ ≤
    lpNorm ((u1 - v1) - (u0 - v0)) 3 (volume.restrict (ball (point k) 2)) at hw_Q_le
  refine ⟨hm_e0, hm_e1, ?_⟩
  linarith [hmono, hadd, hw_Q_le]

end CriticalFlow.Regular
