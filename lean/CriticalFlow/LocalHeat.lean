-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Definitions

@[expose] public section
noncomputable section

namespace CriticalFlow.LocalHeat

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Pointwise

/-!
# Local solenoidal heat subtraction and remainder energy on the large ball

This module implements Section 6 of the manuscript:
1. Explicit definitions of the 3D cross product, tensor divergence, Poincaré/homotopy
   vector potential on the initial slice, its smooth cutoff, the solenoidal spatial
   extension `f_ext`, the 3D free heat evolution `e`, the smooth energy cutoff `χ`,
   and the remainder velocity `w = V - e`.
2. Proof of the exact cutoff extension formula, smoothness, compact support in `B_{2R}`,
   agreement `f_ext = f` on `B_R`, and global solenoidal property `divV f_ext = 0`.
3. Proof of the `L³(ℝ³)` cost bound for `f_ext` from the `L³(B_{2R})` bound on `f`.
4. Proof of the local remainder energy estimate (6.4) independent of the ball radius `R`
   for `R ≥ A ≥ 2`.
-/

/-! ## Vector calculus primitives and algebraic bounds on `Space` -/

/-- Three-dimensional Euclidean cross product on `Space = EuclideanSpace ℝ (Fin 3)`. -/
def cross (a b : Space) : Space :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Divergence of the tensor product `F ⊗ G`, with components `∑_j ∂_j (F_j G_i)`. -/
def divTensor (F G : Space → Space) (y : Space) : Space :=
  ∑ j : Fin 3, dx (fun z => F z j • G z) j y

/-- Continuous linear coordinate projection on `Space`. -/
def coordCLM (i : Fin 3) : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

@[simp]
lemma coordCLM_apply (i : Fin 3) (x : Space) : coordCLM i x = x i := rfl

@[simp]
lemma direction_apply (i j : Fin 3) : direction i j = if j = i then (1 : ℝ) else 0 := by
  simp [direction, PiLp.single_apply]

lemma space_eq_sum_direction (v : Space) : v = ∑ i : Fin 3, (v i) • direction i := by
  ext j
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [direction_apply]

lemma clm_apply_eq_sum_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Space →L[ℝ] E) (v : Space) :
    L v = ∑ i : Fin 3, (v i) • L (direction i) := by
  conv_lhs => rw [space_eq_sum_direction v]
  simp [map_sum, map_smul]

lemma fderiv_apply_eq_sum_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (x v : Space) :
    fderiv ℝ f x v = ∑ i : Fin 3, (v i) • dx f i x :=
  clm_apply_eq_sum_direction (fderiv ℝ f x) v

@[simp]
lemma cross_apply_zero (a b : Space) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp]
lemma cross_apply_one (a b : Space) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp]
lemma cross_apply_two (a b : Space) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

@[simp]
lemma curl_apply_zero (f : Space → Space) (x : Space) :
    curl f x 0 = dx f 1 x 2 - dx f 2 x 1 := rfl

@[simp]
lemma curl_apply_one (f : Space → Space) (x : Space) :
    curl f x 1 = dx f 2 x 0 - dx f 0 x 2 := rfl

@[simp]
lemma curl_apply_two (f : Space → Space) (x : Space) :
    curl f x 2 = dx f 0 x 1 - dx f 1 x 0 := rfl

@[simp]
lemma grad_apply (p : Space → ℝ) (x : Space) (i : Fin 3) :
    grad p x i = dx p i x := rfl

lemma inner_eq_sum_three (a b : Space) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

lemma norm_sq_eq_sum_three (a : Space) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_three]
  ring

/-- Lagrange's bound `‖a × b‖ ≤ ‖a‖ ‖b‖` on `Space`. -/
lemma norm_cross_le (a b : Space) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hsq : ‖cross a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum_three, norm_sq_eq_sum_three, norm_sq_eq_sum_three]
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two]
    have hlag :
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
          ((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
            (a 0 * b 1 - a 1 * b 0) ^ 2) =
          (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 := by ring
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  by_contra hlt
  have hlt' : ‖a‖ * ‖b‖ < ‖cross a b‖ := lt_of_not_ge hlt
  nlinarith [norm_nonneg (cross a b), mul_nonneg (norm_nonneg a) (norm_nonneg b)]

lemma inner_grad_eq_fderiv (p : Space → ℝ) (x v : Space) :
    inner ℝ (grad p x) v = fderiv ℝ p x v := by
  rw [fderiv_apply_eq_sum_dx, inner_eq_sum_three, Fin.sum_univ_three]
  simp [mul_comm]

lemma inner_right_grad_eq_fderiv (p : Space → ℝ) (x v : Space) :
    inner ℝ v (grad p x) = fderiv ℝ p x v := by
  rw [real_inner_comm, inner_grad_eq_fderiv]

lemma norm_grad_le_norm_fderiv (p : Space → ℝ) (x : Space) :
    ‖grad p x‖ ≤ ‖fderiv ℝ p x‖ := by
  by_cases h0 : ‖grad p x‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖grad p x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h1 : ‖grad p x‖ ^ 2 ≤ ‖fderiv ℝ p x‖ * ‖grad p x‖ := by
      calc
        ‖grad p x‖ ^ 2 = inner ℝ (grad p x) (grad p x) := (real_inner_self_eq_norm_sq _).symm
        _ = fderiv ℝ p x (grad p x) := inner_grad_eq_fderiv p x (grad p x)
        _ ≤ ‖fderiv ℝ p x (grad p x)‖ := le_abs_self _
        _ ≤ ‖fderiv ℝ p x‖ * ‖grad p x‖ := ContinuousLinearMap.le_opNorm _ _
    nlinarith

lemma contDiff_cross : ContDiff ℝ ∞ (fun p : Space × Space => cross p.1 p.2) := by
  have h : (fun p : Space × Space => cross p.1 p.2) =
      fun p : Space × Space =>
        (coordCLM 1 p.1 * coordCLM 2 p.2 - coordCLM 2 p.1 * coordCLM 1 p.2) • direction 0 +
        (coordCLM 2 p.1 * coordCLM 0 p.2 - coordCLM 0 p.1 * coordCLM 2 p.2) • direction 1 +
        (coordCLM 0 p.1 * coordCLM 1 p.2 - coordCLM 1 p.1 * coordCLM 0 p.2) • direction 2 := by
    ext p i
    fin_cases i <;> simp [cross, direction_apply]
  rw [h]
  fun_prop

lemma diff_coord {f : Space → Space} {x : Space}
    (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    DifferentiableAt ℝ (fun y => f y j) x :=
  (coordCLM j).differentiableAt.comp x hf

lemma differentiableAt_space_iff {f : Space → Space} {x : Space} :
    DifferentiableAt ℝ f x ↔ ∀ j : Fin 3, DifferentiableAt ℝ (fun y => f y j) x := by
  constructor
  · intro hf j
    exact diff_coord hf j
  · intro hf
    have hsum : f = fun y => ∑ j : Fin 3, (f y j) • direction j := by
      ext y k
      rw [← space_eq_sum_direction (f y)]
    rw [hsum]
    fun_prop

lemma dx_coord {f : Space → Space} {x : Space} (hf : DifferentiableAt ℝ f x)
    (i j : Fin 3) :
    dx (fun y => f y j) i x = dx f i x j := by
  dsimp [dx]
  change fderiv ℝ ((coordCLM j) ∘ f) x (direction i) = coordCLM j (fderiv ℝ f x (direction i))
  rw [fderiv_comp x (coordCLM j).differentiableAt hf, ContinuousLinearMap.fderiv]
  rfl

lemma dx_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (i : Fin 3) (x : Space) :
    dx (fun _ => c) i x = 0 := by
  simp [dx]

lemma dx_id_coord (i j : Fin 3) (x : Space) :
    dx (fun y : Space => y j) i x = if j = i then (1 : ℝ) else 0 := by
  dsimp [dx]
  change fderiv ℝ (coordCLM j) x (direction i) = _
  rw [ContinuousLinearMap.fderiv]
  exact direction_apply i j

lemma dx_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dx (fun y => f y + g y) i x = dx f i x + dx g i x := by
  change fderiv ℝ (f + g) x (direction i) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

lemma dx_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dx (fun y => f y - g y) i x = dx f i x - dx g i x := by
  change fderiv ℝ (f - g) x (direction i) = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

lemma dx_mul {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dx (fun y => f y * g y) i x = dx f i x * g x + f x * dx g i x := by
  change fderiv ℝ (f * g) x (direction i) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [dx, mul_comm, add_comm]

lemma dx_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Space → ℝ} {f : Space → E} {x : Space}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    dx (fun y => φ y • f y) i x = dx φ i x • f x + φ x • dx f i x := by
  change fderiv ℝ (φ • f) x (direction i) = _
  rw [(hφ.hasFDerivAt.smul hf.hasFDerivAt).fderiv]
  simp [dx, add_comm]

lemma dx_comp_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {c : ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f (c • x)) (i : Fin 3) :
    dx (fun y => f (c • y)) i x = c • dx f i (c • x) := by
  dsimp [dx]
  have hlin : HasFDerivAt (fun y : Space => c • y) (c • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).const_smul c
  have hcomp : HasFDerivAt (fun y : Space => f (c • y))
      ((fderiv ℝ f (c • x)).comp (c • ContinuousLinearMap.id ℝ Space)) x :=
    hf.hasFDerivAt.comp x hlin
  rw [hcomp.fderiv]
  simp

lemma grad_comp_smul {φ : Space → ℝ} {c : ℝ} {x : Space}
    (hφ : DifferentiableAt ℝ φ (c • x)) :
    grad (fun y => φ (c • y)) x = c • grad φ (c • x) := by
  ext i
  simp [grad, dx_comp_smul hφ]

lemma lap_comp_smul {φ : Space → ℝ} {c : ℝ} {x : Space}
    (hφ : ContDiff ℝ 2 φ) :
    lap (fun y => φ (c • y)) x = c ^ 2 * lap φ (c • x) := by
  unfold lap
  have h1 : ∀ i : Fin 3, dx (fun y => φ (c • y)) i = fun y => c * dx φ i (c • y) := by
    intro i; ext y
    exact dx_comp_smul (hφ.differentiable (by decide) (c • y)) i
  have hdiff_dx : ∀ i : Fin 3, Differentiable ℝ (dx φ i) := by
    intro i
    have hfd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.comp hfd).differentiable
      (by decide)
  calc
    ∑ i : Fin 3, dx (dx (fun y => φ (c • y)) i) i x
      = ∑ i : Fin 3, dx (fun y => c * dx φ i (c • y)) i x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h1 i]
    _ = ∑ i : Fin 3, c ^ 2 * dx (dx φ i) i (c • x) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsub : DifferentiableAt ℝ (fun y : Space => dx φ i (c • y)) x :=
            (hdiff_dx i (c • x)).comp x (by fun_prop)
          rw [dx_mul (differentiableAt_const c) hsub i, dx_const, zero_mul, zero_add,
            dx_comp_smul (hdiff_dx i (c • x))]
          ring
    _ = c ^ 2 * ∑ i : Fin 3, dx (dx φ i) i (c • x) := by
          rw [Finset.mul_sum]

/-- When `divV F y = 0`, `div(F ⊗ G)(y) = (F(y) · ∇) G(y)`. -/
lemma divTensor_eq_fderiv_of_divV_eq_zero {F G : Space → Space} {y : Space}
    (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) (hdiv : divV F y = 0) :
    divTensor F G y = fderiv ℝ G y (F y) := by
  dsimp [divTensor]
  rw [fderiv_apply_eq_sum_dx]
  have hstep : ∑ j : Fin 3, dx (fun z => F z j • G z) j y =
      (∑ j : Fin 3, dx F j y j) • G y + ∑ j : Fin 3, F y j • dx G j y := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dx_smul (diff_coord hF j) hG, dx_coord hF]
  rw [hstep, show (∑ j : Fin 3, dx F j y j) = divV F y from rfl, hdiv, zero_smul, zero_add]

/-- Product rule for curl: `∇ × (φ A) = φ (∇ × A) + ∇φ × A`. -/
lemma curl_smul {φ : Space → ℝ} {A : Space → Space} {y : Space}
    (hφ : DifferentiableAt ℝ φ y) (hA : DifferentiableAt ℝ A y) :
    curl (fun z => φ z • A z) y = φ y • curl A y + cross (grad φ y) (A y) := by
  have hsmul : DifferentiableAt ℝ (fun z => φ z • A z) y := hφ.smul hA
  have hc : ∀ i j : Fin 3, dx (fun z => φ z • A z) i y j =
      dx φ i y * A y j + φ y * dx A i y j := by
    intro i j
    rw [← dx_coord hsmul]
    change dx (fun z => φ z * A z j) i y = _
    rw [dx_mul hφ (diff_coord hA j), dx_coord hA]
  ext k
  fin_cases k
  · change curl (fun z => φ z • A z) y 0 = φ y * curl A y 0 + cross (grad φ y) (A y) 0
    simp only [curl_apply_zero, cross_apply_zero, grad_apply, hc]
    ring
  · change curl (fun z => φ z • A z) y 1 = φ y * curl A y 1 + cross (grad φ y) (A y) 1
    simp only [curl_apply_one, cross_apply_one, grad_apply, hc]
    ring
  · change curl (fun z => φ z • A z) y 2 = φ y * curl A y 2 + cross (grad φ y) (A y) 2
    simp only [curl_apply_two, cross_apply_two, grad_apply, hc]
    ring

/-- The divergence of a curl vanishes for any `C²` vector field on `Space`. -/
lemma divV_curl_eq_zero {Ψ : Space → Space} {y : Space} (hΨ : ContDiffAt ℝ 2 Ψ y) :
    divV (curl Ψ) y = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ Ψ y :=
    hΨ.isSymmSndFDerivAt (by simp)
  have hΨ1 : ContDiffAt ℝ 1 (fderiv ℝ Ψ) y := hΨ.fderiv_right (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) y := hΨ1.differentiableAt (by decide)
  have hdx_diff : ∀ i k : Fin 3, DifferentiableAt ℝ (fun z => dx Ψ i z k) y := by
    intro i k
    let L : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
      (coordCLM k).comp (ContinuousLinearMap.apply ℝ Space (direction i))
    exact L.differentiableAt.comp y hfd_diff
  have hdx2 : ∀ i j k : Fin 3,
      dx (fun z => dx Ψ j z k) i y = (fderiv ℝ (fderiv ℝ Ψ) y (direction i) (direction j)) k := by
    intro i j k
    let L : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
      (coordCLM k).comp (ContinuousLinearMap.apply ℝ Space (direction j))
    dsimp [dx]
    change fderiv ℝ (L ∘ fderiv ℝ Ψ) y (direction i) = _
    rw [fderiv_comp y L.differentiableAt hfd_diff, L.fderiv]
    rfl
  have hcomm : ∀ i j k : Fin 3,
      dx (fun z => dx Ψ j z k) i y = dx (fun z => dx Ψ i z k) j y := by
    intro i j k
    rw [hdx2 i j k, hdx2 j i k, hsymm.eq (direction i) (direction j)]
  have hcurl_diff : DifferentiableAt ℝ (curl Ψ) y := by
    rw [differentiableAt_space_iff]
    intro k
    fin_cases k
    · exact (hdx_diff 1 2).sub (hdx_diff 2 1)
    · exact (hdx_diff 2 0).sub (hdx_diff 0 2)
    · exact (hdx_diff 0 1).sub (hdx_diff 1 0)
  dsimp [divV]
  rw [Fin.sum_univ_three]
  rw [← dx_coord hcurl_diff 0 0, ← dx_coord hcurl_diff 1 1, ← dx_coord hcurl_diff 2 2]
  simp only [curl_apply_zero, curl_apply_one, curl_apply_two]
  rw [dx_sub (hdx_diff 1 2) (hdx_diff 2 1) 0,
      dx_sub (hdx_diff 2 0) (hdx_diff 0 2) 1,
      dx_sub (hdx_diff 0 1) (hdx_diff 1 0) 2]
  rw [hcomm 1 0 2, hcomm 2 0 1, hcomm 2 1 0]
  ring

/-! ## Smooth cutoffs `ζ` and `χ` with explicit derivative scaling -/

/-- Specification of the initial-slice smooth cutoff `ζ`: smooth, supported in `B_2`,
equal to `1` on `B_1`, with values in `[0, 1]`. -/
structure IsSliceCutoff (ζ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  tsupport_subset : tsupport ζ ⊆ ball (0 : Space) 2
  eq_one : ∀ z ∈ ball (0 : Space) 1, ζ z = 1
  nonneg : ∀ z, 0 ≤ ζ z
  le_one : ∀ z, ζ z ≤ 1

/-- Bundled smooth bump on `Space` equal to `1` on `B_1` and supported in `B_{3/2} ⊂ B_2`. -/
def sliceBump : ContDiffBump (0 : Space) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩

/-- Explicit smooth cutoff `ζ` supported in `B_2` and equal to `1` on `B_1`. -/
def sliceCutoff : Space → ℝ := sliceBump

lemma isSliceCutoff_sliceCutoff : IsSliceCutoff sliceCutoff where
  smooth := sliceBump.contDiff (n := ⊤)
  tsupport_subset := by
    change tsupport (sliceBump : Space → ℝ) ⊆ ball (0 : Space) 2
    rw [sliceBump.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [sliceBump])
  eq_one _ hz := sliceBump.one_of_mem_closedBall (ball_subset_closedBall hz)
  nonneg _ := sliceBump.nonneg
  le_one _ := sliceBump.le_one

lemma IsSliceCutoff.hasCompactSupport {ζ : Space → ℝ} (hζ : IsSliceCutoff ζ) :
    HasCompactSupport ζ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2)
    (subset_tsupport ζ |>.trans hζ.tsupport_subset |>.trans ball_subset_closedBall)

lemma IsSliceCutoff.exists_grad_bound {ζ : Space → ℝ} (hζ : IsSliceCutoff ζ) :
    ∃ C_ζ : ℝ, 0 < C_ζ ∧ ∀ z : Space, ‖grad ζ z‖ ≤ C_ζ := by
  have hcont : Continuous (fun z => ‖fderiv ℝ ζ z‖) :=
    (hζ.smooth.continuous_fderiv (by simp)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun z => ?_⟩
  refine (norm_grad_le_norm_fderiv ζ z).trans ?_
  by_cases hz : z ∈ closedBall (0 : Space) 2
  · have := hM z hz
    simp only [Real.norm_eq_abs, abs_norm] at this
    linarith [le_max_left M 0]
  · have hnot : z ∉ tsupport ζ := fun h => hz (ball_subset_closedBall (hζ.tsupport_subset h))
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    have hf0 : fderiv ℝ ζ z = 0 := by
      rw [hnot.fderiv_eq]
      simp
    rw [hf0, norm_zero]
    positivity

/-- Specification of the large-ball smooth cutoff `χ` on `B_R`, equal to `1` on `B_{3R/4}`,
with first and second derivatives bounded by `C_1 R⁻¹` and `C_2 R⁻²`. -/
structure IsEnergyCutoff (χ : Space → ℝ) (R C₁ C₂ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  tsupport_subset : tsupport χ ⊆ ball (0 : Space) R
  eq_one : ∀ y ∈ ball (0 : Space) (3 * R / 4), χ y = 1
  nonneg : ∀ y, 0 ≤ χ y
  le_one : ∀ y, χ y ≤ 1
  grad_bound : ∀ y, ‖grad χ y‖ ≤ C₁ * R⁻¹
  lap_bound : ∀ y, |lap χ y| ≤ C₂ * R⁻¹ ^ 2

/-- Bundled unit-scale energy bump equal to `1` on `B_{3/4}` and supported in `B_{7/8} ⊂ B_1`. -/
def unitEnergyBumpData : ContDiffBump (0 : Space) :=
  ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩

/-- Reference unit-scale energy bump function. -/
def unitEnergyBump : Space → ℝ := unitEnergyBumpData

/-- Rescaled energy cutoff `χ_R(y) = χ_0(R⁻¹ y)` on `B_R`. -/
def energyCutoff (R : ℝ) (y : Space) : ℝ :=
  unitEnergyBump (R⁻¹ • y)

lemma exists_energyCutoff_constants :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ R : ℝ, 0 < R →
      IsEnergyCutoff (energyCutoff R) R C₁ C₂ := by
  have hsmooth0 : ContDiff ℝ ∞ unitEnergyBump := unitEnergyBumpData.contDiff (n := ⊤)
  have htsupp0 : tsupport unitEnergyBump = closedBall (0 : Space) (7 / 8) :=
    unitEnergyBumpData.tsupport_eq
  have h1 : ContDiff ℝ ∞ (fderiv ℝ unitEnergyBump) :=
    hsmooth0.fderiv_right (by norm_num)
  have hcont_dx : ∀ i : Fin 3, ContDiff ℝ ∞ (dx unitEnergyBump i) := by
    intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.comp h1
  have hcont1 : Continuous (fun z => ‖grad unitEnergyBump z‖) := by
    have hgrad_sum : grad unitEnergyBump =
        fun z => ∑ i : Fin 3, (dx unitEnergyBump i z) • direction i := by
      ext z j
      have hv := space_eq_sum_direction (grad unitEnergyBump z)
      exact congrArg (fun v : Space => v j) hv
    have hcont_grad : Continuous (grad unitEnergyBump) := by
      rw [hgrad_sum]
      have h_each : ∀ i : Fin 3, Continuous (fun z => (dx unitEnergyBump i z) • direction i) :=
        fun i => (hcont_dx i).continuous.smul continuous_const
      fun_prop
    exact hcont_grad.norm
  have hcont2 : Continuous (fun z => |lap unitEnergyBump z|) := by
    have h_each : ∀ i : Fin 3, Continuous (dx (dx unitEnergyBump i) i) := fun i =>
      ((ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.comp
        ((hcont_dx i).fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
    have hcont_lap : Continuous (lap unitEnergyBump) := by
      unfold lap
      fun_prop
    exact hcont_lap.abs
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn
    hcont1.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn
    hcont2.continuousOn
  refine ⟨max M₁ 0 + 1, max M₂ 0 + 1, by positivity, by positivity, fun R hR => ?_⟩
  refine
    { smooth := by
        unfold energyCutoff
        exact hsmooth0.comp (by fun_prop)
      tsupport_subset := ?_
      eq_one := ?_
      nonneg := fun _ => unitEnergyBumpData.nonneg
      le_one := fun _ => unitEnergyBumpData.le_one
      grad_bound := ?_
      lap_bound := ?_ }
  · intro y hy
    have hy' : R⁻¹ • y ∈ tsupport unitEnergyBump := by
      have hsub : Function.support (energyCutoff R) ⊆ (fun z : Space => R⁻¹ • z) ⁻¹'
          tsupport unitEnergyBump :=
        fun z hz => subset_tsupport _ hz
      have hclosed : IsClosed ((fun z : Space => R⁻¹ • z) ⁻¹' tsupport unitEnergyBump) :=
        (isClosed_tsupport _).preimage (by fun_prop)
      exact closure_minimal hsub hclosed hy
    rw [htsupp0, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)] at hy'
    rw [mem_ball_zero_iff]
    have : ‖y‖ ≤ 7 / 8 * R := by
      have := mul_le_mul_of_nonneg_left hy' hR.le
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_comm R] at this
    linarith
  · intro y hy
    dsimp [energyCutoff, unitEnergyBump]
    apply unitEnergyBumpData.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [mem_ball_zero_iff] at hy
    have := mul_le_mul_of_nonneg_left hy.le (inv_nonneg.mpr hR.le)
    have hEq : R⁻¹ * (3 * R / 4) = 3 / 4 := by field_simp
    rw [hEq] at this
    exact this
  · intro y
    unfold energyCutoff
    rw [grad_comp_smul (hsmooth0.differentiable (by simp) _), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hR.le)
    by_cases hz : R⁻¹ • y ∈ closedBall (0 : Space) 1
    · have := hM₁ _ hz
      simp only [Real.norm_eq_abs, abs_norm] at this
      linarith [le_max_left M₁ 0]
    · have hnot : R⁻¹ • y ∉ tsupport unitEnergyBump := by
        intro h
        rw [htsupp0] at h
        exact hz (closedBall_subset_closedBall (by norm_num) h)
      rw [notMem_tsupport_iff_eventuallyEq] at hnot
      have hg0 : grad unitEnergyBump (R⁻¹ • y) = 0 := by
        ext i
        simp [grad_apply, dx, hnot.fderiv_eq]
      rw [hg0, norm_zero]
      positivity
  · intro y
    unfold energyCutoff
    rw [lap_comp_smul (hsmooth0.of_le (by simp)), abs_mul,
      abs_of_pos (pow_pos (inv_pos.mpr hR) 2), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases hz : R⁻¹ • y ∈ closedBall (0 : Space) 1
    · have := hM₂ _ hz
      simp only [Real.norm_eq_abs, abs_abs] at this
      linarith [le_max_left M₂ 0]
    · have hnot : R⁻¹ • y ∉ tsupport unitEnergyBump := by
        intro h
        rw [htsupp0] at h
        exact hz (closedBall_subset_closedBall (by norm_num) h)
      rw [notMem_tsupport_iff_eventuallyEq] at hnot
      have hl0 : lap unitEnergyBump (R⁻¹ • y) = 0 := by
        unfold lap
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1' : dx unitEnergyBump i =ᶠ[𝓝 (R⁻¹ • y)] 0 := by
          obtain ⟨U, hU0, hU_open, hyU⟩ := _root_.eventually_nhds_iff.mp hnot
          refine _root_.eventually_nhds_iff.mpr ⟨U, ?_, hU_open, hyU⟩
          intro w hw
          have hev : unitEnergyBump =ᶠ[𝓝 w] 0 :=
            _root_.eventually_nhds_iff.mpr ⟨U, hU0, hU_open, hw⟩
          simp [dx, hev.fderiv_eq]
        simp [dx, h1'.fderiv_eq]
      rw [hl0, abs_zero]
      positivity

/-! ## Homotopy vector potential and solenoidal initial-slice extension -/

/-- The Poincaré / homotopy vector potential `∫_0^1 λ (f(λ y) × y) dλ` on `Space`. -/
def homotopyPotential (f : Space → Space) (y : Space) : Space :=
  ∫ t in (0 : ℝ)..1, t • cross (f (t • y)) y

/-- Spatial cutoff of the homotopy vector potential on the initial slice at radius `R`. -/
def cutoffHomotopyPotential (f : Space → Space) (ζ : Space → ℝ) (R : ℝ) (y : Space) : Space :=
  ζ (R⁻¹ • y) • homotopyPotential f y

/-- Solenoidal spatial extension `f_ext(y) = ∇ × [ζ(y/R) ∫_0^1 λ f(λ y) × y dλ]`. -/
def solenoidalExtension (f : Space → Space) (ζ : Space → ℝ) (R : ℝ) (y : Space) : Space :=
  curl (cutoffHomotopyPotential f ζ R) y

/-- Pointwise radial derivative identity (in coordinates) for the curl of `y ↦ f(t y) × y`
when `divV f(t y) = 0`. -/
lemma smul_curl_cross_eq_deriv_coord {f : Space → Space} {y : Space} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t • y)) (hdiv : divV f (t • y) = 0) (k : Fin 3) :
    HasDerivAt (fun s : ℝ => s ^ 2 * f (s • y) k)
      (t * curl (fun z => cross (f (t • z)) z) y k) t := by
  have hd_s2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  have hd_sy : HasDerivAt (fun s : ℝ => s • y) y t := by
    simpa using (hasDerivAt_id t).smul_const y
  have hf_k : DifferentiableAt ℝ (fun z : Space => f z k) (t • y) := diff_coord hf k
  have hd_fsy : HasDerivAt (fun s : ℝ => f (s • y) k) (fderiv ℝ (fun z => f z k) (t • y) y) t := by
    change HasDerivAt ((fun z : Space => f z k) ∘ fun s : ℝ => s • y) _ t
    exact HasFDerivAt.comp_hasDerivAt t hf_k.hasFDerivAt hd_sy
  have hd_prod : HasDerivAt (fun s : ℝ => s ^ 2 * f (s • y) k)
      (2 * t * f (t • y) k + t ^ 2 * fderiv ℝ (fun z => f z k) (t • y) y) t :=
    hd_s2.mul hd_fsy
  refine hd_prod.congr_deriv ?_
  have hft : DifferentiableAt ℝ (fun z => f (t • z)) y :=
    hf.comp y (by fun_prop)
  have hid : DifferentiableAt ℝ (fun z : Space => z) y := differentiableAt_id
  have hp01 : DifferentiableAt ℝ (fun z : Space => f (t • z) 0 * z 1) y :=
    (diff_coord hft 0).mul (diff_coord hid 1)
  have hp10 : DifferentiableAt ℝ (fun z : Space => f (t • z) 1 * z 0) y :=
    (diff_coord hft 1).mul (diff_coord hid 0)
  have hp12 : DifferentiableAt ℝ (fun z : Space => f (t • z) 1 * z 2) y :=
    (diff_coord hft 1).mul (diff_coord hid 2)
  have hp21 : DifferentiableAt ℝ (fun z : Space => f (t • z) 2 * z 1) y :=
    (diff_coord hft 2).mul (diff_coord hid 1)
  have hp20 : DifferentiableAt ℝ (fun z : Space => f (t • z) 2 * z 0) y :=
    (diff_coord hft 2).mul (diff_coord hid 0)
  have hp02 : DifferentiableAt ℝ (fun z : Space => f (t • z) 0 * z 2) y :=
    (diff_coord hft 0).mul (diff_coord hid 2)
  have hg_diff : DifferentiableAt ℝ (fun z => cross (f (t • z)) z) y := by
    rw [differentiableAt_space_iff]
    intro j
    fin_cases j
    · exact hp12.sub hp21
    · exact hp20.sub hp02
    · exact hp01.sub hp10
  have hft_dx : ∀ i j : Fin 3, dx (fun z => f (t • z) j) i y = t * dx f i (t • y) j := by
    intro i j
    rw [dx_coord hft, dx_comp_smul hf, PiLp.smul_apply, smul_eq_mul]
  have hdiv_sum : dx f 0 (t • y) 0 + dx f 1 (t • y) 1 + dx f 2 (t • y) 2 = 0 := by
    simpa [divV, Fin.sum_univ_three] using hdiv
  have hfderiv_k : fderiv ℝ (fun z => f z k) (t • y) y =
      y 0 * dx f 0 (t • y) k + y 1 * dx f 1 (t • y) k + y 2 * dx f 2 (t • y) k := by
    rw [fderiv_apply_eq_sum_dx, Fin.sum_univ_three]
    simp [dx_coord hf]
  rw [hfderiv_k]
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · change 2 * t * f (t • y) 0 +
        t ^ 2 * (y 0 * dx f 0 (t • y) 0 + y 1 * dx f 1 (t • y) 0 + y 2 * dx f 2 (t • y) 0) =
      t * curl (fun z => cross (f (t • z)) z) y 0
    rw [curl_apply_zero, ← dx_coord hg_diff 1 2, ← dx_coord hg_diff 2 1]
    simp only [cross_apply_two, cross_apply_one]
    rw [dx_sub hp01 hp10 1, dx_sub hp20 hp02 2,
        dx_mul (diff_coord hft 0) (diff_coord hid 1) 1,
        dx_mul (diff_coord hft 1) (diff_coord hid 0) 1,
        dx_mul (diff_coord hft 2) (diff_coord hid 0) 2,
        dx_mul (diff_coord hft 0) (diff_coord hid 2) 2]
    simp only [hft_dx, dx_id_coord]
    norm_num
    linear_combination (t ^ 2 * y 0) * hdiv_sum
  · change 2 * t * f (t • y) 1 +
        t ^ 2 * (y 0 * dx f 0 (t • y) 1 + y 1 * dx f 1 (t • y) 1 + y 2 * dx f 2 (t • y) 1) =
      t * curl (fun z => cross (f (t • z)) z) y 1
    rw [curl_apply_one, ← dx_coord hg_diff 2 0, ← dx_coord hg_diff 0 2]
    simp only [cross_apply_zero, cross_apply_two]
    rw [dx_sub hp12 hp21 2, dx_sub hp01 hp10 0,
        dx_mul (diff_coord hft 1) (diff_coord hid 2) 2,
        dx_mul (diff_coord hft 2) (diff_coord hid 1) 2,
        dx_mul (diff_coord hft 0) (diff_coord hid 1) 0,
        dx_mul (diff_coord hft 1) (diff_coord hid 0) 0]
    simp only [hft_dx, dx_id_coord]
    norm_num
    linear_combination (t ^ 2 * y 1) * hdiv_sum
  · change 2 * t * f (t • y) 2 +
        t ^ 2 * (y 0 * dx f 0 (t • y) 2 + y 1 * dx f 1 (t • y) 2 + y 2 * dx f 2 (t • y) 2) =
      t * curl (fun z => cross (f (t • z)) z) y 2
    rw [curl_apply_two, ← dx_coord hg_diff 0 1, ← dx_coord hg_diff 1 0]
    simp only [cross_apply_one, cross_apply_zero]
    rw [dx_sub hp20 hp02 0, dx_sub hp12 hp21 1,
        dx_mul (diff_coord hft 2) (diff_coord hid 0) 0,
        dx_mul (diff_coord hft 0) (diff_coord hid 2) 0,
        dx_mul (diff_coord hft 1) (diff_coord hid 2) 1,
        dx_mul (diff_coord hft 2) (diff_coord hid 1) 1]
    simp only [hft_dx, dx_id_coord]
    norm_num
    linear_combination (t ^ 2 * y 2) * hdiv_sum
  · omega

lemma isOpen_homotopyDomain (R : ℝ) :
    IsOpen {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} :=
  isOpen_ball.preimage (continuous_snd.smul continuous_fst)

lemma smul_mem_ball_of_mem_Icc {R t : ℝ} {y : Space}
    (hy : y ∈ ball (0 : Space) (2 * R)) (ht : t ∈ Icc (0 : ℝ) 1) :
    t • y ∈ ball (0 : Space) (2 * R) := by
  rw [mem_ball_zero_iff] at hy ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc
    t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
    _ = ‖y‖ := one_mul _
    _ < 2 * R := hy

lemma subset_homotopyDomain (R : ℝ) :
    ball (0 : Space) (2 * R) ×ˢ Icc (0 : ℝ) 1 ⊆
      {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} := by
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  exact smul_mem_ball_of_mem_Icc hy ht

lemma contDiffOn_homotopyIntegrand_open {f : Space → Space} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R))) :
    ContDiffOn ℝ ∞ (Function.uncurry fun (y : Space) (t : ℝ) => t • cross (f (t • y)) y)
      {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} := by
  have hmaps : MapsTo (fun p : Space × ℝ => p.2 • p.1)
      {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} (ball (0 : Space) (2 * R)) :=
    fun _ hp => hp
  have hscale : ContDiffOn ℝ ∞ (fun p : Space × ℝ => p.2 • p.1)
      {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} :=
    contDiffOn_snd.smul contDiffOn_fst
  have hf_comp : ContDiffOn ℝ ∞ (fun p : Space × ℝ => f (p.2 • p.1))
      {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} :=
    hf.comp hscale hmaps
  have hcross : ContDiffOn ℝ ∞ (fun p : Space × ℝ => cross (f (p.2 • p.1)) p.1)
      {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} :=
    contDiff_cross.comp_contDiffOn (hf_comp.prodMk contDiffOn_fst)
  exact contDiffOn_snd.smul hcross

lemma contDiffOn_homotopyIntegrand {f : Space → Space} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R))) :
    ContDiffOn ℝ ∞ (Function.uncurry fun (y : Space) (t : ℝ) => t • cross (f (t • y)) y)
      (ball (0 : Space) (2 * R) ×ˢ Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  exact (contDiffOn_homotopyIntegrand_open hf).mono (subset_homotopyDomain R)

/-- Smoothness of the homotopy vector potential on `B_{2R}`. -/
lemma contDiffOn_homotopyPotential {f : Space → Space} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R))) :
    ContDiffOn ℝ ∞ (homotopyPotential f) (ball (0 : Space) (2 * R)) :=
  ContDiffOn.parametric_intervalIntegral isOpen_ball (contDiffOn_homotopyIntegrand hf)

/-- Scalar directional derivative of `homotopyPotential f` on `B_{2R}` via 1D parametric integral. -/
lemma dx_homotopyPotential_coord {f : Space → Space} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R)))
    {y : Space} (hy : y ∈ ball (0 : Space) (2 * R)) (i j : Fin 3) :
    dx (homotopyPotential f) i y j =
      ∫ t in (0 : ℝ)..1, t * dx (fun z => cross (f (t • z)) z) i y j := by
  let γ : ℝ → Space := fun s => y + s • direction i
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = y := by simp [γ]
  have hγ_deriv : HasDerivAt γ (direction i) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => y) 0 0 := hasDerivAt_const 0 y
    have h2 : HasDerivAt (fun s : ℝ => s • direction i) (direction i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (direction i)
    convert h1.add h2 using 1
    simp
  have hA_diff : DifferentiableAt ℝ (homotopyPotential f) y :=
    ((contDiffOn_homotopyPotential hf).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)
  have hAj_diff : DifferentiableAt ℝ (fun z : Space => homotopyPotential f z j) y :=
    diff_coord hA_diff j
  have hA_coord_deriv : HasDerivAt (fun s : ℝ => homotopyPotential f (γ s) j)
      (dx (homotopyPotential f) i y j) 0 := by
    rw [← dx_coord hA_diff i j]
    dsimp [dx]
    have hAj' : HasFDerivAt (fun z : Space => homotopyPotential f z j)
        (fderiv ℝ (fun z : Space => homotopyPotential f z j) y) (γ 0) := by
      rw [hγ0]
      exact hAj_diff.hasFDerivAt
    exact hAj'.comp_hasDerivAt 0 hγ_deriv
  let U_s : Set ℝ := γ ⁻¹' ball (0 : Space) (2 * R)
  have hUs_open : IsOpen U_s := isOpen_ball.preimage hγ_cont
  have h0_mem : (0 : ℝ) ∈ U_s := by simp [U_s, hγ0, hy]
  let G : ℝ → ℝ → ℝ := fun s t => coordCLM j (t • cross (f (t • γ s)) (γ s))
  have hF_open_cont : ContinuousOn
      (Function.uncurry fun (z : Space) (t : ℝ) => t • cross (f (t • z)) z)
      {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} :=
    (contDiffOn_homotopyIntegrand_open hf).continuousOn
  have hG_ev : (fun s : ℝ => homotopyPotential f (γ s) j) =ᶠ[𝓝 0]
      (fun s : ℝ => ∫ t in (0 : ℝ)..1, G s t) := by
    filter_upwards [hUs_open.mem_nhds h0_mem] with s hs
    have hcont_t : ContinuousOn (fun t : ℝ => t • cross (f (t • γ s)) (γ s)) (Icc 0 1) := by
      have hmap : MapsTo (fun t : ℝ => (γ s, t)) (Icc 0 1)
          {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} :=
        fun t ht => smul_mem_ball_of_mem_Icc hs ht
      have hc1 : ContinuousOn (fun t : ℝ => (γ s, t)) (Icc 0 1) :=
        (continuous_const.prodMk continuous_id).continuousOn
      exact hF_open_cont.comp hc1 hmap
    have hint_s : IntervalIntegrable (fun t : ℝ => t • cross (f (t • γ s)) (γ s)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le zero_le_one]
    exact ((coordCLM j).intervalIntegral_comp_comm hint_s).symm
  have hG_smooth : ContDiffOn ℝ 1 (Function.uncurry G) (U_s ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hmap : MapsTo (fun p : ℝ × ℝ => (γ p.1, p.2)) (U_s ×ˢ Set.uIcc (0 : ℝ) 1)
        (ball (0 : Space) (2 * R) ×ˢ Set.uIcc (0 : ℝ) 1) := fun p hp => ⟨hp.1, hp.2⟩
    have hγ_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (γ p.1, p.2)) (U_s ×ˢ Set.uIcc (0 : ℝ) 1) := by
      dsimp [γ]
      fun_prop
    have hF1 : ContDiffOn ℝ 1
        (Function.uncurry fun (z : Space) (t : ℝ) => t • cross (f (t • z)) z)
        (ball (0 : Space) (2 * R) ×ˢ Set.uIcc (0 : ℝ) 1) :=
      (contDiffOn_homotopyIntegrand hf).of_le (by simp)
    exact (coordCLM j).contDiff.comp_contDiffOn (hF1.comp hγ_cd hmap)
  have hG_fderiv : HasFDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..1, G s t)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun s => G s t) 0) 0 :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hUs_open.mem_nhds h0_mem) hG_smooth
  have hInt_fderiv : IntervalIntegrable (fun t : ℝ => fderiv ℝ (fun s => G s t) 0) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    let W_s : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 • γ p.1 ∈ ball (0 : Space) (2 * R)}
    have hWs_open : IsOpen W_s :=
      isOpen_ball.preimage (continuous_snd.smul (hγ_cont.comp continuous_fst))
    have hG_Ws : ContDiffOn ℝ 1 (Function.uncurry G) W_s := by
      have hmap : MapsTo (fun p : ℝ × ℝ => (γ p.1, p.2)) W_s
          {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)} := fun _ hp => hp
      have hγ_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (γ p.1, p.2)) W_s := by
        dsimp [γ]; fun_prop
      exact (coordCLM j).contDiff.comp_contDiffOn
        (((contDiffOn_homotopyIntegrand_open hf).of_le (by simp)).comp hγ_cd hmap)
    have hcontW : ContinuousOn (fderiv ℝ (Function.uncurry G)) W_s :=
      hG_Ws.continuousOn_fderiv_of_isOpen hWs_open le_rfl
    have hmap0 : MapsTo (fun t : ℝ => ((0 : ℝ), t)) (Icc 0 1) W_s := by
      intro t ht
      change t • γ 0 ∈ ball (0 : Space) (2 * R)
      rw [hγ0]
      exact smul_mem_ball_of_mem_Icc hy ht
    have hc0 : ContinuousOn (fun t : ℝ => ((0 : ℝ), t)) (Icc 0 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hcomp : ContinuousOn
        (fun t : ℝ => (fderiv ℝ (Function.uncurry G) (0, t)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ)) (Icc 0 1) :=
      ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp_continuousOn (hcontW.comp hc0 hmap0)
    refine hcomp.congr fun t ht => ?_
    have hmem : ((0 : ℝ), t) ∈ W_s := hmap0 ht
    have hdiff_unc : DifferentiableAt ℝ (Function.uncurry G) (0, t) :=
      (hG_Ws.contDiffAt (hWs_open.mem_nhds hmem)).differentiableAt (by decide)
    have hhas : HasFDerivAt (fun s : ℝ => (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const t 0)
    exact (hdiff_unc.hasFDerivAt.comp 0 hhas).fderiv
  have hA_deriv2 : HasDerivAt (fun s : ℝ => homotopyPotential f (γ s) j)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ t in (0 : ℝ)..1, fderiv ℝ (fun s => G s t) 0)) 0 :=
    (hG_fderiv.hasDerivAt).congr_of_eventuallyEq hG_ev
  rw [hA_coord_deriv.unique hA_deriv2]
  rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hInt_fderiv]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hty : t • y ∈ ball (0 : Space) (2 * R) := smul_mem_ball_of_mem_Icc hy ht
  have hf_ty : DifferentiableAt ℝ f (t • y) :=
    (hf.contDiffAt (isOpen_ball.mem_nhds hty)).differentiableAt (by simp)
  have hft : DifferentiableAt ℝ (fun z => f (t • z)) y :=
    hf_ty.comp y (by fun_prop)
  have hid : DifferentiableAt ℝ (fun z : Space => z) y := differentiableAt_id
  have hg_diff : DifferentiableAt ℝ (fun z => cross (f (t • z)) z) y := by
    rw [differentiableAt_space_iff]
    intro k
    fin_cases k
    · exact ((diff_coord hft 1).mul (diff_coord hid 2)).sub
        ((diff_coord hft 2).mul (diff_coord hid 1))
    · exact ((diff_coord hft 2).mul (diff_coord hid 0)).sub
        ((diff_coord hft 0).mul (diff_coord hid 2))
    · exact ((diff_coord hft 0).mul (diff_coord hid 1)).sub
        ((diff_coord hft 1).mul (diff_coord hid 0))
  have hgj_diff : DifferentiableAt ℝ (fun z : Space => cross (f (t • z)) z j) y :=
    diff_coord hg_diff j
  have hGt_deriv : HasDerivAt (fun s : ℝ => G s t)
      (t * dx (fun z => cross (f (t • z)) z) i y j) 0 := by
    rw [← dx_coord hg_diff i j]
    have h1 : HasDerivAt (fun s : ℝ => cross (f (t • γ s)) (γ s) j)
        (dx (fun z => cross (f (t • z)) z j) i y) 0 := by
      dsimp [dx]
      have hgj' : HasFDerivAt (fun z : Space => cross (f (t • z)) z j)
          (fderiv ℝ (fun z : Space => cross (f (t • z)) z j) y) (γ 0) := by
        rw [hγ0]
        exact hgj_diff.hasFDerivAt
      exact hgj'.comp_hasDerivAt 0 hγ_deriv
    have h2 : HasDerivAt (fun s : ℝ => t * cross (f (t • γ s)) (γ s) j)
        (t * dx (fun z => cross (f (t • z)) z j) i y) 0 := h1.const_mul t
    exact h2
  change fderiv ℝ (fun s => G s t) 0 1 = _
  rw [← hGt_deriv.deriv]
  rfl

lemma continuousOn_homotopy_dx {f : Space → Space} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R)))
    {y : Space} (hy : y ∈ ball (0 : Space) (2 * R)) (i j : Fin 3) :
    ContinuousOn (fun t : ℝ => t * dx (fun z => cross (f (t • z)) z) i y j) (Icc 0 1) := by
  let W : Set (Space × ℝ) := {p : Space × ℝ | p.2 • p.1 ∈ ball (0 : Space) (2 * R)}
  have hW_open : IsOpen W := isOpen_homotopyDomain R
  let H : Space → ℝ → Space := fun z t => cross (f (t • z)) z
  have hHW : ContDiffOn ℝ ∞ (Function.uncurry H) W := by
    have hmaps : MapsTo (fun p : Space × ℝ => p.2 • p.1) W (ball (0 : Space) (2 * R)) :=
      fun _ hp => hp
    have hscale : ContDiffOn ℝ ∞ (fun p : Space × ℝ => p.2 • p.1) W :=
      contDiffOn_snd.smul contDiffOn_fst
    exact contDiff_cross.comp_contDiffOn ((hf.comp hscale hmaps).prodMk contDiffOn_fst)
  let H_j : Space × ℝ → ℝ := fun p => coordCLM j (Function.uncurry H p)
  have hHj : ContDiffOn ℝ 1 H_j W :=
    ((coordCLM j).contDiff.comp_contDiffOn hHW).of_le (by simp)
  have hcontW : ContinuousOn (fderiv ℝ H_j) W :=
    hHj.continuousOn_fderiv_of_isOpen hW_open le_rfl
  have hmap : MapsTo (fun t : ℝ => (y, t)) (Icc 0 1) W :=
    fun t ht => smul_mem_ball_of_mem_Icc hy ht
  let eval_dir : (Space × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (direction i, (0 : ℝ))
  have hcomp : ContinuousOn (fun t : ℝ => t * eval_dir (fderiv ℝ H_j (y, t))) (Icc 0 1) :=
    continuousOn_id.mul (eval_dir.continuous.comp_continuousOn
      (hcontW.comp (continuous_const.prodMk continuous_id).continuousOn hmap))
  refine hcomp.congr fun t ht => ?_
  congr 1
  have hmem : (y, t) ∈ W := hmap ht
  have hdiff_unc : DifferentiableAt ℝ H_j (y, t) :=
    (hHj.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by decide)
  have hhas : HasFDerivAt (fun z : Space => (z, t))
      (ContinuousLinearMap.inl ℝ Space ℝ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  have hty : t • y ∈ ball (0 : Space) (2 * R) := hmem
  have hf_ty : DifferentiableAt ℝ f (t • y) :=
    (hf.contDiffAt (isOpen_ball.mem_nhds hty)).differentiableAt (by simp)
  have hft : DifferentiableAt ℝ (fun z => f (t • z)) y := hf_ty.comp y (by fun_prop)
  have hid : DifferentiableAt ℝ (fun z : Space => z) y := differentiableAt_id
  have hg_diff : DifferentiableAt ℝ (fun z => H z t) y := by
    rw [differentiableAt_space_iff]
    intro k
    fin_cases k
    · exact ((diff_coord hft 1).mul (diff_coord hid 2)).sub
        ((diff_coord hft 2).mul (diff_coord hid 1))
    · exact ((diff_coord hft 2).mul (diff_coord hid 0)).sub
        ((diff_coord hft 0).mul (diff_coord hid 2))
    · exact ((diff_coord hft 0).mul (diff_coord hid 1)).sub
        ((diff_coord hft 1).mul (diff_coord hid 0))
  rw [← dx_coord hg_diff i j]
  dsimp [dx, eval_dir, H_j]
  change fderiv ℝ (H_j ∘ fun z => (z, t)) y (direction i) = fderiv ℝ H_j (y, t) (direction i, 0)
  rw [(hdiff_unc.hasFDerivAt.comp y hhas).fderiv]
  rfl

/-- The curl of the homotopy vector potential recovers `f` on `B_{2R}` whenever `divV f = 0`. -/
theorem curl_homotopyPotential_eq {f : Space → Space} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R)))
    (hdiv : ∀ z ∈ ball (0 : Space) (2 * R), divV f z = 0) :
    ∀ y ∈ ball (0 : Space) (2 * R), curl (homotopyPotential f) y = f y := by
  intro y hy
  have hInt_ij : ∀ i j : Fin 3,
      IntervalIntegrable (fun t : ℝ => t * dx (fun z => cross (f (t • z)) z) i y j) volume 0 1 := by
    intro i j
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_homotopy_dx hf hy i j
  have hftc : ∀ (k : Fin 3),
      IntervalIntegrable (fun t : ℝ => t * curl (fun z => cross (f (t • z)) z) y k) volume 0 1 →
      ∫ t in (0 : ℝ)..1, t * curl (fun z => cross (f (t • z)) z) y k = f y k := by
    intro k hint_k
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s ^ 2 * f (s • y) k)
          (t * curl (fun z => cross (f (t • z)) z) y k) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hty : t • y ∈ ball (0 : Space) (2 * R) := smul_mem_ball_of_mem_Icc hy ht
      have hf_ty : DifferentiableAt ℝ f (t • y) :=
        (hf.contDiffAt (isOpen_ball.mem_nhds hty)).differentiableAt (by simp)
      have hd := smul_curl_cross_eq_deriv_coord hf_ty (hdiv (t • y) hty) k
      exact hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_k]
    simp
  have hc0 : curl (homotopyPotential f) y 0 = f y 0 := by
    rw [curl_apply_zero, dx_homotopyPotential_coord hf hy 1 2,
      dx_homotopyPotential_coord hf hy 2 1,
      ← intervalIntegral.integral_sub (hInt_ij 1 2) (hInt_ij 2 1)]
    have hint0 : IntervalIntegrable
        (fun t : ℝ => t * curl (fun z => cross (f (t • z)) z) y 0) volume 0 1 := by
      simpa [curl_apply_zero, mul_sub] using (hInt_ij 1 2).sub (hInt_ij 2 1)
    simpa [curl_apply_zero, mul_sub] using hftc 0 hint0
  have hc1 : curl (homotopyPotential f) y 1 = f y 1 := by
    rw [curl_apply_one, dx_homotopyPotential_coord hf hy 2 0,
      dx_homotopyPotential_coord hf hy 0 2,
      ← intervalIntegral.integral_sub (hInt_ij 2 0) (hInt_ij 0 2)]
    have hint1 : IntervalIntegrable
        (fun t : ℝ => t * curl (fun z => cross (f (t • z)) z) y 1) volume 0 1 := by
      simpa [curl_apply_one, mul_sub] using (hInt_ij 2 0).sub (hInt_ij 0 2)
    simpa [curl_apply_one, mul_sub] using hftc 1 hint1
  have hc2 : curl (homotopyPotential f) y 2 = f y 2 := by
    rw [curl_apply_two, dx_homotopyPotential_coord hf hy 0 1,
      dx_homotopyPotential_coord hf hy 1 0,
      ← intervalIntegral.integral_sub (hInt_ij 0 1) (hInt_ij 1 0)]
    have hint2 : IntervalIntegrable
        (fun t : ℝ => t * curl (fun z => cross (f (t • z)) z) y 2) volume 0 1 := by
      simpa [curl_apply_two, mul_sub] using (hInt_ij 0 1).sub (hInt_ij 1 0)
    simpa [curl_apply_two, mul_sub] using hftc 2 hint2
  ext ⟨k, hk⟩
  rcases k with _ | _ | _ | k
  · exact hc0
  · exact hc1
  · exact hc2
  · omega

/-- Closed support of `y ↦ ζ(R⁻¹ y)` lies strictly inside `B_{2R}` when `R > 0`. -/
lemma IsSliceCutoff.tsupport_comp_inv_smul_subset {ζ : Space → ℝ}
    (hζ : IsSliceCutoff ζ) {R : ℝ} (hR : 0 < R) :
    tsupport (fun y : Space => ζ (R⁻¹ • y)) ⊆ ball (0 : Space) (2 * R) := by
  intro y hy
  have hy' : R⁻¹ • y ∈ tsupport ζ := by
    have hsub : Function.support (fun z : Space => ζ (R⁻¹ • z)) ⊆
        (fun z : Space => R⁻¹ • z) ⁻¹' tsupport ζ :=
      fun z hz => subset_tsupport _ hz
    have hclosed : IsClosed ((fun z : Space => R⁻¹ • z) ⁻¹' tsupport ζ) :=
      (isClosed_tsupport ζ).preimage (by fun_prop)
    exact closure_minimal hsub hclosed hy
  have hlt : R⁻¹ • y ∈ ball (0 : Space) 2 := hζ.tsupport_subset hy'
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hlt
  rw [mem_ball_zero_iff]
  have := mul_lt_mul_of_pos_left hlt hR
  rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_comm R 2] at this

/-- Global smoothness of the cutoff homotopy potential `Ψ(y) = ζ(y/R) A_hom(f)(y)` on `Space`. -/
theorem contDiff_cutoffHomotopyPotential {f : Space → Space} {ζ : Space → ℝ} {R : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ) (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R))) :
    ContDiff ℝ ∞ (cutoffHomotopyPotential f ζ R) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ ball (0 : Space) (2 * R)
  · have hA : ContDiffAt ℝ ∞ (homotopyPotential f) y :=
      (contDiffOn_homotopyPotential hf).contDiffAt (isOpen_ball.mem_nhds hy)
    have hζ_cd : ContDiff ℝ ∞ (fun z : Space => ζ (R⁻¹ • z)) :=
      hζ.smooth.comp (by fun_prop)
    exact hζ_cd.contDiffAt.smul hA
  · have hnot : y ∉ tsupport (fun z : Space => ζ (R⁻¹ • z)) :=
      fun h => hy (hζ.tsupport_comp_inv_smul_subset hR h)
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    have hev0 : cutoffHomotopyPotential f ζ R =ᶠ[𝓝 y] 0 := by
      filter_upwards [hnot] with z hz
      simp [cutoffHomotopyPotential, hz]
    exact (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq hev0

/-- Global smoothness of the solenoidal spatial extension `f_ext` on `Space`. -/
theorem contDiff_solenoidalExtension {f : Space → Space} {ζ : Space → ℝ} {R : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ) (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R))) :
    ContDiff ℝ ∞ (solenoidalExtension f ζ R) := by
  have hΨ := contDiff_cutoffHomotopyPotential hR hζ hf
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (cutoffHomotopyPotential f ζ R)) :=
    hΨ.fderiv_right (by norm_num)
  have hdx : ∀ i j : Fin 3, ContDiff ℝ ∞
      (fun y => dx (cutoffHomotopyPotential f ζ R) i y j) := by
    intro i j
    let L : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
      (coordCLM j).comp (ContinuousLinearMap.apply ℝ Space (direction i))
    exact L.contDiff.comp hfd
  have hsum : solenoidalExtension f ζ R = fun y =>
      (dx (cutoffHomotopyPotential f ζ R) 1 y 2 -
        dx (cutoffHomotopyPotential f ζ R) 2 y 1) • direction 0 +
      (dx (cutoffHomotopyPotential f ζ R) 2 y 0 -
        dx (cutoffHomotopyPotential f ζ R) 0 y 2) • direction 1 +
      (dx (cutoffHomotopyPotential f ζ R) 0 y 1 -
        dx (cutoffHomotopyPotential f ζ R) 1 y 0) • direction 2 := by
    ext y k
    fin_cases k <;> simp [solenoidalExtension, curl, direction_apply]
  rw [hsum]
  have hs0 : ContDiff ℝ ∞ (fun y : Space =>
      (dx (cutoffHomotopyPotential f ζ R) 1 y 2 -
        dx (cutoffHomotopyPotential f ζ R) 2 y 1) • direction 0) :=
    ((hdx 1 2).sub (hdx 2 1)).smul contDiff_const
  have hs1 : ContDiff ℝ ∞ (fun y : Space =>
      (dx (cutoffHomotopyPotential f ζ R) 2 y 0 -
        dx (cutoffHomotopyPotential f ζ R) 0 y 2) • direction 1) :=
    ((hdx 2 0).sub (hdx 0 2)).smul contDiff_const
  have hs2 : ContDiff ℝ ∞ (fun y : Space =>
      (dx (cutoffHomotopyPotential f ζ R) 0 y 1 -
        dx (cutoffHomotopyPotential f ζ R) 1 y 0) • direction 2) :=
    ((hdx 0 1).sub (hdx 1 0)).smul contDiff_const
  exact (hs0.add hs1).add hs2

/-- Exact cutoff extension formula valid everywhere on `Space`:
`f_ext(y) = ζ(y/R) f(y) + R⁻¹ (∇ζ)(y/R) × ∫_0^1 λ (f(λ y) × y) dλ`. -/
theorem solenoidalExtension_eq {f : Space → Space} {ζ : Space → ℝ} {R : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R)))
    (hdiv : ∀ z ∈ ball (0 : Space) (2 * R), divV f z = 0) (y : Space) :
    solenoidalExtension f ζ R y =
      ζ (R⁻¹ • y) • f y +
        R⁻¹ • cross (grad ζ (R⁻¹ • y)) (homotopyPotential f y) := by
  by_cases hy : y ∈ ball (0 : Space) (2 * R)
  · unfold solenoidalExtension cutoffHomotopyPotential
    have hζ_cd : ContDiff ℝ ∞ (fun z : Space => ζ (R⁻¹ • z)) :=
      hζ.smooth.comp (by fun_prop)
    have hζ_diff : DifferentiableAt ℝ (fun z : Space => ζ (R⁻¹ • z)) y :=
      hζ_cd.differentiable (by simp) y
    have hA_diff : DifferentiableAt ℝ (homotopyPotential f) y :=
      ((contDiffOn_homotopyPotential hf).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by simp)
    rw [curl_smul hζ_diff hA_diff, curl_homotopyPotential_eq hf hdiv y hy,
      grad_comp_smul (hζ.smooth.differentiable (by simp) (R⁻¹ • y))]
    ext k
    fin_cases k <;> simp [cross] <;> ring
  · have hnot : y ∉ tsupport (fun z : Space => ζ (R⁻¹ • z)) :=
      fun h => hy (hζ.tsupport_comp_inv_smul_subset hR h)
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    have hζ0 : ζ (R⁻¹ • y) = 0 := hnot.eq_of_nhds
    have hgrad0 : grad ζ (R⁻¹ • y) = 0 := by
      have hg : grad (fun z : Space => ζ (R⁻¹ • z)) y = 0 := by
        ext i
        simp [grad_apply, dx, hnot.fderiv_eq]
      rw [grad_comp_smul (hζ.smooth.differentiable (by simp) (R⁻¹ • y))] at hg
      exact (smul_eq_zero.mp hg).resolve_left (inv_ne_zero hR.ne')
    have hev0 : cutoffHomotopyPotential f ζ R =ᶠ[𝓝 y] 0 := by
      filter_upwards [hnot] with z hz
      simp [cutoffHomotopyPotential, hz]
    have hcurl0 : solenoidalExtension f ζ R y = 0 := by
      unfold solenoidalExtension
      ext k
      fin_cases k <;> simp [curl, dx, hev0.fderiv_eq]
    rw [hcurl0, hζ0, hgrad0]
    ext k
    fin_cases k <;> simp [cross]

/-- The solenoidal extension `f_ext` agrees with `f` on `B_R`. -/
theorem solenoidalExtension_eq_on_ball {f : Space → Space} {ζ : Space → ℝ} {R : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R)))
    (hdiv : ∀ z ∈ ball (0 : Space) (2 * R), divV f z = 0) :
    ∀ y ∈ ball (0 : Space) R, solenoidalExtension f ζ R y = f y := by
  intro y hy
  have hev1 : (fun z : Space => ζ (R⁻¹ • z)) =ᶠ[𝓝 y] 1 := by
    refine eventually_nhds_iff.mpr ⟨ball (0 : Space) R, ?_, isOpen_ball, hy⟩
    intro z hz
    apply hζ.eq_one
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_lt_iff₀ hR).mpr (by simpa using hz)
  have hζ1 : ζ (R⁻¹ • y) = 1 := hev1.eq_of_nhds
  have hgrad0 : grad ζ (R⁻¹ • y) = 0 := by
    have hg : grad (fun z : Space => ζ (R⁻¹ • z)) y = 0 := by
      ext i
      simp [grad_apply, dx, hev1.fderiv_eq]
    rw [grad_comp_smul (hζ.smooth.differentiable (by simp) (R⁻¹ • y))] at hg
    exact (smul_eq_zero.mp hg).resolve_left (inv_ne_zero hR.ne')
  rw [solenoidalExtension_eq hR hζ hf hdiv y, hζ1, hgrad0]
  ext k
  fin_cases k <;> simp [cross]

/-- Compact support of `f_ext` inside `B_{2R}`. -/
theorem tsupport_solenoidalExtension_subset {f : Space → Space} {ζ : Space → ℝ} {R : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ) :
    tsupport (solenoidalExtension f ζ R) ⊆ ball (0 : Space) (2 * R) := by
  refine (closure_minimal ?_ (isClosed_tsupport (fun z : Space => ζ (R⁻¹ • z)))).trans
    (hζ.tsupport_comp_inv_smul_subset hR)
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  rw [notMem_tsupport_iff_eventuallyEq] at hnot
  have hev0 : cutoffHomotopyPotential f ζ R =ᶠ[𝓝 y] 0 := by
    filter_upwards [hnot] with z hz
    simp [cutoffHomotopyPotential, hz]
  apply hy
  unfold solenoidalExtension
  ext k
  fin_cases k <;> simp [curl, dx, hev0.fderiv_eq]

theorem hasCompactSupport_solenoidalExtension {f : Space → Space} {ζ : Space → ℝ} {R : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ) :
    HasCompactSupport (solenoidalExtension f ζ R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (2 * R))
    ((subset_tsupport _).trans <|
      (tsupport_solenoidalExtension_subset hR hζ).trans ball_subset_closedBall)

/-- The extended slice `f_ext` is globally divergence-free on `Space`. -/
theorem divV_solenoidalExtension_eq_zero {f : Space → Space} {ζ : Space → ℝ} {R : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R))) (y : Space) :
    divV (solenoidalExtension f ζ R) y = 0 :=
  divV_curl_eq_zero
    ((contDiff_cutoffHomotopyPotential hR hζ hf).contDiffAt.of_le (by simp))

/-! ## `L³(ℝ³)` cost bound for the solenoidal spatial extension `f_ext` -/

lemma add_pow_three_le_four_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * a ^ 3 + 4 * b ^ 3 := by
  have : 4 * a ^ 3 + 4 * b ^ 3 - (a + b) ^ 3 = 3 * (a - b) ^ 2 * (a + b) := by ring
  nlinarith [sq_nonneg (a - b)]

/-- Cubic Jensen inequality on `(0, 1]` from `(φ - m)² (φ + 2m) ≥ 0`. -/
lemma setIntegral_Ioc_pow_three_ge {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ φ t) :
    (∫ t in Ioc (0 : ℝ) 1, φ t) ^ 3 ≤ ∫ t in Ioc (0 : ℝ) 1, (φ t) ^ 3 := by
  let m : ℝ := ∫ t in Ioc (0 : ℝ) 1, φ t
  have hm_nn : 0 ≤ m := setIntegral_nonneg measurableSet_Ioc hφ_nn
  have hint1 : IntegrableOn φ (Ioc (0 : ℝ) 1) volume :=
    hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint3 : IntegrableOn (fun t => (φ t) ^ 3) (Ioc (0 : ℝ) 1) volume :=
    (hφ_cont.pow 3).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_lin : IntegrableOn (fun t => 3 * m ^ 2 * φ t - 2 * m ^ 3) (Ioc (0 : ℝ) 1) volume :=
    (hint1.const_mul (3 * m ^ 2)).sub (integrableOn_const (by simp))
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, 3 * m ^ 2 * φ t - 2 * m ^ 3 ≤ (φ t) ^ 3 := by
    intro t ht
    have hnn := hφ_nn t ht
    have : (φ t) ^ 3 - (3 * m ^ 2 * φ t - 2 * m ^ 3) = (φ t - m) ^ 2 * (φ t + 2 * m) := by ring
    nlinarith [sq_nonneg (φ t - m)]
  have hle := setIntegral_mono_on hint_lin hint3 measurableSet_Ioc hpt
  rw [integral_sub (hint1.const_mul _) (integrableOn_const (by simp)),
    integral_const_mul, setIntegral_const] at hle
  have hvol : volume.real (Ioc (0 : ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Ioc]
  rw [hvol] at hle
  simp only [smul_eq_mul, one_mul] at hle
  change m ^ 3 ≤ _
  linarith

/-- Pointwise cubic bound on `f_ext` inside `B_{2R}`. -/
lemma norm_solenoidalExtension_pow_three_le {f : Space → Space} {ζ : Space → ℝ}
    {R C_ζ : ℝ} (hR : 0 < R) (hC_ζ : 0 ≤ C_ζ) (hζ : IsSliceCutoff ζ)
    (hgrad_ζ : ∀ z, ‖grad ζ z‖ ≤ C_ζ)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R)))
    (hdiv : ∀ z ∈ ball (0 : Space) (2 * R), divV f z = 0)
    {y : Space} (hy : y ∈ ball (0 : Space) (2 * R)) :
    ‖solenoidalExtension f ζ R y‖ ^ 3 ≤
      4 * ‖f y‖ ^ 3 +
        32 * C_ζ ^ 3 * ∫ t in Ioc (0 : ℝ) 1, t ^ 3 * ‖f (t • y)‖ ^ 3 := by
  rw [solenoidalExtension_eq hR hζ hf hdiv y]
  have h1 : ‖ζ (R⁻¹ • y) • f y‖ ≤ ‖f y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζ.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζ.le_one _)
  have hcont_f : ContinuousOn f (ball (0 : Space) (2 * R)) := hf.continuousOn
  have hmap_ty : MapsTo (fun t : ℝ => t • y) (Icc (0 : ℝ) 1) (ball (0 : Space) (2 * R)) :=
    fun t ht => smul_mem_ball_of_mem_Icc hy ht
  have hcont_fty : ContinuousOn (fun t : ℝ => f (t • y)) (Icc 0 1) := by
    have hc_ty : ContinuousOn (fun t : ℝ => t • y) (Icc 0 1) :=
      (continuous_id.smul continuous_const).continuousOn
    exact hcont_f.comp hc_ty hmap_ty
  have hcont_φ : ContinuousOn (fun t : ℝ => t * ‖f (t • y)‖) (Icc 0 1) :=
    continuousOn_id.mul hcont_fty.norm
  have h2 : ‖R⁻¹ • cross (grad ζ (R⁻¹ • y)) (homotopyPotential f y)‖ ≤
      2 * C_ζ * ∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hcr := norm_cross_le (grad ζ (R⁻¹ • y)) (homotopyPotential f y)
    have hA_le : ‖homotopyPotential f y‖ ≤ 2 * R * ∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖ := by
      unfold homotopyPotential
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_lhs : IntegrableOn (fun t : ℝ => ‖t • cross (f (t • y)) y‖) (Ioc 0 1) volume := by
        have hcont_cr : ContinuousOn (fun t : ℝ => t • cross (f (t • y)) y) (Icc 0 1) := by
          have h1' : ContinuousOn (fun t : ℝ => cross (f (t • y)) y) (Icc 0 1) :=
            contDiff_cross.continuous.comp_continuousOn (hcont_fty.prodMk continuousOn_const)
          exact continuousOn_id.smul h1'
        exact hcont_cr.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_rhs : IntegrableOn (fun t : ℝ => 2 * R * (t * ‖f (t • y)‖)) (Ioc 0 1) volume :=
        (hcont_φ.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul (2 * R)
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun t ht => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      have hy_lt : ‖y‖ ≤ 2 * R := (mem_ball_zero_iff.mp hy).le
      have hc2 := norm_cross_le (f (t • y)) y
      calc
        t * ‖cross (f (t • y)) y‖ ≤ t * (‖f (t • y)‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hc2 ht.1.le
        _ ≤ t * (‖f (t • y)‖ * (2 * R)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hy_lt (norm_nonneg _)) ht.1.le
        _ = 2 * R * (t * ‖f (t • y)‖) := by ring
    calc
      R⁻¹ * ‖cross (grad ζ (R⁻¹ • y)) (homotopyPotential f y)‖
        ≤ R⁻¹ * (C_ζ * (2 * R * ∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
            exact hcr.trans (mul_le_mul (hgrad_ζ _) hA_le (norm_nonneg _) hC_ζ)
      _ = 2 * C_ζ * ∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖ := by
            field_simp
  have hsum_norm : ‖ζ (R⁻¹ • y) • f y +
      R⁻¹ • cross (grad ζ (R⁻¹ • y)) (homotopyPotential f y)‖ ≤
      ‖f y‖ + 2 * C_ζ * ∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖ :=
    (norm_add_le _ _).trans (add_le_add h1 h2)
  have hnn_int : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖ :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg ht.1.le (norm_nonneg _)
  have hpow3 : ‖ζ (R⁻¹ • y) • f y +
      R⁻¹ • cross (grad ζ (R⁻¹ • y)) (homotopyPotential f y)‖ ^ 3 ≤
      (‖f y‖ + 2 * C_ζ * ∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_norm 3
  refine hpow3.trans ?_
  refine (add_pow_three_le_four_mul _ _ (norm_nonneg _) (by positivity)).trans ?_
  have hjensen := setIntegral_Ioc_pow_three_ge hcont_φ
    (fun t ht => mul_nonneg ht.1.le (norm_nonneg _))
  have hrew : (∫ t in Ioc (0 : ℝ) 1, (t * ‖f (t • y)‖) ^ 3) =
      ∫ t in Ioc (0 : ℝ) 1, t ^ 3 * ‖f (t • y)‖ ^ 3 := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
  rw [hrew] at hjensen
  have hmul : (2 * C_ζ * ∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖) ^ 3 ≤
      8 * C_ζ ^ 3 * ∫ t in Ioc (0 : ℝ) 1, t ^ 3 * ‖f (t • y)‖ ^ 3 := by
    calc
      (2 * C_ζ * ∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖) ^ 3
        = 8 * C_ζ ^ 3 * (∫ t in Ioc (0 : ℝ) 1, t * ‖f (t • y)‖) ^ 3 := by ring
      _ ≤ 8 * C_ζ ^ 3 * ∫ t in Ioc (0 : ℝ) 1, t ^ 3 * ‖f (t • y)‖ ^ 3 :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)
  linarith

/-- Global `L³` integrability of `f_ext` on `Space`. -/
theorem integrable_solenoidalExtension_pow_three {f : Space → Space} {ζ : Space → ℝ} {R : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R))) :
    Integrable (fun y => ‖solenoidalExtension f ζ R y‖ ^ 3) volume := by
  have hcont : Continuous (fun y => ‖solenoidalExtension f ζ R y‖ ^ 3) :=
    ((contDiff_solenoidalExtension hR hζ hf).continuous.norm).pow 3
  have hcs : HasCompactSupport (fun y => ‖solenoidalExtension f ζ R y‖ ^ 3) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (2 * R)) ?_
    intro y hy
    rw [Function.mem_support] at hy
    have hy' : y ∈ Function.support (solenoidalExtension f ζ R) := by
      rw [Function.mem_support]
      intro h0
      apply hy
      simp [h0]
    exact ball_subset_closedBall (tsupport_solenoidalExtension_subset hR hζ (subset_tsupport _ hy'))
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Rescaled spatial `L³` bound `∫_{B_{2R}} t³ ‖f(t y)‖³ dy ≤ A³` for `t ∈ (0, 1]`. -/
lemma setIntegral_scale_pow_three_le {f : Space → Space} {R A t : ℝ}
    (_hR : 0 < R) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hf_int : IntegrableOn (fun z => ‖f z‖ ^ 3) (ball (0 : Space) (2 * R)) volume)
    (hf_mass : cubeMass f (ball (0 : Space) (2 * R)) ≤ A ^ 3) :
    ∫ y in ball (0 : Space) (2 * R), t ^ 3 * ‖f (t • y)‖ ^ 3 ≤ A ^ 3 := by
  rw [integral_const_mul]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z : Space => ‖f z‖ ^ 3)
    (ball (0 : Space) (2 * R)) ht.1]
  have hfin : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  rw [hfin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ht.1.ne'), one_mul]
  have hsub : t • ball (0 : Space) (2 * R) ⊆ ball (0 : Space) (2 * R) := by
    rintro _ ⟨y, hy, rfl⟩
    exact smul_mem_ball_of_mem_Icc hy (Ioc_subset_Icc_self ht)
  refine (setIntegral_mono_set hf_int (ae_of_all _ fun z => by positivity)
    (ae_of_all _ fun z hz => hsub hz)).trans hf_mass

/-- Quantitative global `L³(ℝ³)` cost bound for `f_ext`:
`∫_{ℝ³} ‖f_ext(y)‖³ dy ≤ (4 + 32 C_ζ³) A³`, independent of `R`. -/
theorem cubeMass_solenoidalExtension_le {f : Space → Space} {ζ : Space → ℝ}
    {R A C_ζ : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hC_ζ : 0 ≤ C_ζ)
    (hζ : IsSliceCutoff ζ) (hgrad_ζ : ∀ z, ‖grad ζ z‖ ≤ C_ζ)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Space) (2 * R)))
    (hdiv : ∀ z ∈ ball (0 : Space) (2 * R), divV f z = 0)
    (hf_int : IntegrableOn (fun z => ‖f z‖ ^ 3) (ball (0 : Space) (2 * R)) volume)
    (hf_mass : cubeMass f (ball (0 : Space) (2 * R)) ≤ A ^ 3) :
    cubeMass (solenoidalExtension f ζ R) univ ≤ (4 + 32 * C_ζ ^ 3) * A ^ 3 := by
  have hint_ext := integrable_solenoidalExtension_pow_three hR hζ hf
  have hsupp_ball : ∀ y ∉ ball (0 : Space) (2 * R),
      ‖solenoidalExtension f ζ R y‖ ^ 3 = 0 := by
    intro y hy
    have hnot : y ∉ Function.support (solenoidalExtension f ζ R) :=
      fun h => hy (tsupport_solenoidalExtension_subset hR hζ (subset_tsupport _ h))
    rw [Function.notMem_support] at hnot
    simp [hnot]
  have heq_ball : cubeMass (solenoidalExtension f ζ R) univ =
      ∫ y in ball (0 : Space) (2 * R), ‖solenoidalExtension f ζ R y‖ ^ 3 := by
    unfold cubeMass
    rw [Measure.restrict_univ,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_ball]
  rw [heq_ball]
  -- Bound via `ℝ≥0∞` Lebesgue integral and Tonelli (`lintegral_lintegral_swap`) to avoid
  -- product Bochner integrability boilerplate.
  have h_nn : ∀ y, 0 ≤ ‖solenoidalExtension f ζ R y‖ ^ 3 := fun _ => by positivity
  have h_ofReal : ENNReal.ofReal (∫ y in ball (0 : Space) (2 * R),
      ‖solenoidalExtension f ζ R y‖ ^ 3) ≤
      ENNReal.ofReal ((4 + 32 * C_ζ ^ 3) * A ^ 3) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_ext.integrableOn
      (ae_of_all _ h_nn)]
    have hpt_enn : ∀ y ∈ ball (0 : Space) (2 * R),
        ENNReal.ofReal (‖solenoidalExtension f ζ R y‖ ^ 3) ≤
          ENNReal.ofReal 4 * ENNReal.ofReal (‖f y‖ ^ 3) +
          ENNReal.ofReal (32 * C_ζ ^ 3) *
            ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ 3 * ‖f (t • y)‖ ^ 3) := by
      intro y hy
      have hle := norm_solenoidalExtension_pow_three_le hR hC_ζ hζ hgrad_ζ hf hdiv hy
      have hint_t : IntegrableOn (fun t : ℝ => t ^ 3 * ‖f (t • y)‖ ^ 3) (Ioc 0 1) volume := by
        have hmap : MapsTo (fun t : ℝ => t • y) (Icc (0 : ℝ) 1) (ball (0 : Space) (2 * R)) :=
          fun t ht => smul_mem_ball_of_mem_Icc hy ht
        have hc_ty : ContinuousOn (fun t : ℝ => t • y) (Icc 0 1) :=
          (continuous_id.smul continuous_const).continuousOn
        have hc_f : ContinuousOn (fun t : ℝ => f (t • y)) (Icc 0 1) :=
          hf.continuousOn.comp hc_ty hmap
        have hc_prod : ContinuousOn (fun t : ℝ => t ^ 3 * ‖f (t • y)‖ ^ 3) (Icc 0 1) :=
          (continuousOn_id.pow 3).mul (hc_f.norm.pow 3)
        exact hc_prod.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      calc
        ENNReal.ofReal (‖solenoidalExtension f ζ R y‖ ^ 3)
          ≤ ENNReal.ofReal (4 * ‖f y‖ ^ 3 +
              32 * C_ζ ^ 3 * ∫ t in Ioc (0 : ℝ) 1, t ^ 3 * ‖f (t • y)‖ ^ 3) :=
            ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal 4 * ENNReal.ofReal (‖f y‖ ^ 3) +
              ENNReal.ofReal (32 * C_ζ ^ 3) *
                ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, t ^ 3 * ‖f (t • y)‖ ^ 3) := by
            rw [ENNReal.ofReal_add (by positivity)
              (mul_nonneg (by positivity)
                (setIntegral_nonneg measurableSet_Ioc fun t ht =>
                  mul_nonneg (pow_nonneg ht.1.le 3) (by positivity))),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal 4 * ENNReal.ofReal (‖f y‖ ^ 3) +
              ENNReal.ofReal (32 * C_ζ ^ 3) *
                ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ 3 * ‖f (t • y)‖ ^ 3) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_t
              (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
                mul_nonneg (pow_nonneg ht.1.le 3) (by positivity))]
    have hmeas_f : AEMeasurable (fun y : Space => ENNReal.ofReal (‖f y‖ ^ 3))
        (volume.restrict (ball (0 : Space) (2 * R))) :=
      (hf.continuousOn.norm.pow 3).aemeasurable isOpen_ball.measurableSet |>.ennreal_ofReal
    have hmeas_prod : AEMeasurable
        (Function.uncurry fun (y : Space) (t : ℝ) =>
          ENNReal.ofReal (t ^ 3 * ‖f (t • y)‖ ^ 3))
        ((volume.restrict (ball (0 : Space) (2 * R))).prod (volume.restrict (Ioc 0 1))) := by
      rw [Measure.prod_restrict]
      have hmap : MapsTo (fun p : Space × ℝ => p.2 • p.1)
          (ball (0 : Space) (2 * R) ×ˢ Ioc (0 : ℝ) 1) (ball (0 : Space) (2 * R)) :=
        fun p hp => smul_mem_ball_of_mem_Icc hp.1 (Ioc_subset_Icc_self hp.2)
      have hc_sc : ContinuousOn (fun p : Space × ℝ => p.2 • p.1)
          (ball (0 : Space) (2 * R) ×ˢ Ioc (0 : ℝ) 1) :=
        (continuous_snd.smul continuous_fst).continuousOn
      have hc_f : ContinuousOn (fun p : Space × ℝ => f (p.2 • p.1))
          (ball (0 : Space) (2 * R) ×ˢ Ioc (0 : ℝ) 1) :=
        hf.continuousOn.comp hc_sc hmap
      have hc_real : ContinuousOn (fun p : Space × ℝ => p.2 ^ 3 * ‖f (p.2 • p.1)‖ ^ 3)
          (ball (0 : Space) (2 * R) ×ˢ Ioc (0 : ℝ) 1) :=
        (continuousOn_snd.pow 3).mul (hc_f.norm.pow 3)
      have hcont_p : ContinuousOn
          (fun p : Space × ℝ => ENNReal.ofReal (p.2 ^ 3 * ‖f (p.2 • p.1)‖ ^ 3))
          (ball (0 : Space) (2 * R) ×ˢ Ioc (0 : ℝ) 1) :=
        ENNReal.continuous_ofReal.comp_continuousOn hc_real
      exact hcont_p.aemeasurable (isOpen_ball.measurableSet.prod measurableSet_Ioc)
    have hmeas_right : AEMeasurable
        (fun y : Space => ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ 3 * ‖f (t • y)‖ ^ 3))
        (volume.restrict (ball (0 : Space) (2 * R))) :=
      hmeas_prod.lintegral_prod_right'
    refine (setLIntegral_mono' isOpen_ball.measurableSet hpt_enn).trans ?_
    rw [lintegral_add_left' (hmeas_f.const_mul _),
      lintegral_const_mul'' _ hmeas_f,
      lintegral_const_mul'' _ hmeas_right,
      lintegral_lintegral_swap hmeas_prod]
    have hterm1 : ∫⁻ y in ball (0 : Space) (2 * R), ENNReal.ofReal (‖f y‖ ^ 3) ≤
        ENNReal.ofReal (A ^ 3) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal hf_mass
    have hterm2 : ∫⁻ t in Ioc (0 : ℝ) 1,
        (∫⁻ y in ball (0 : Space) (2 * R), ENNReal.ofReal (t ^ 3 * ‖f (t • y)‖ ^ 3)) ≤
        ENNReal.ofReal (A ^ 3) := by
      have h_each : ∀ t ∈ Ioc (0 : ℝ) 1,
          (∫⁻ y in ball (0 : Space) (2 * R), ENNReal.ofReal (t ^ 3 * ‖f (t • y)‖ ^ 3)) ≤
            ENNReal.ofReal (A ^ 3) := by
        intro t ht
        have hf_ind : Integrable ((ball (0 : Space) (2 * R)).indicator
            (fun z => ‖f z‖ ^ 3)) volume :=
          (integrable_indicator_iff isOpen_ball.measurableSet).mpr hf_int
        have hf_sc : IntegrableOn (fun y : Space => t ^ 3 * ‖f (t • y)‖ ^ 3)
            (ball (0 : Space) (2 * R)) volume := by
          have h1 : IntegrableOn (fun y : Space =>
              (ball (0 : Space) (2 * R)).indicator (fun z => ‖f z‖ ^ 3) (t • y))
              (ball (0 : Space) (2 * R)) volume :=
            (hf_ind.comp_smul ht.1.ne').integrableOn
          refine IntegrableOn.congr_fun (h1.const_mul (t ^ 3)) (fun y hy => ?_)
            isOpen_ball.measurableSet
          have hty : t • y ∈ ball (0 : Space) (2 * R) :=
            smul_mem_ball_of_mem_Icc hy (Ioc_subset_Icc_self ht)
          simp [Set.indicator_of_mem hty]
        rw [← ofReal_integral_eq_lintegral_ofReal hf_sc
          (ae_of_all _ fun y => mul_nonneg (pow_nonneg ht.1.le 3) (by positivity))]
        exact ENNReal.ofReal_le_ofReal (setIntegral_scale_pow_three_le hR ht hf_int hf_mass)
      calc
        ∫⁻ t in Ioc (0 : ℝ) 1,
            (∫⁻ y in ball (0 : Space) (2 * R), ENNReal.ofReal (t ^ 3 * ‖f (t • y)‖ ^ 3))
          ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (A ^ 3) :=
            setLIntegral_mono' measurableSet_Ioc h_each
        _ = ENNReal.ofReal (A ^ 3) * volume (Ioc (0 : ℝ) 1) := setLIntegral_const _ _
        _ = ENNReal.ofReal (A ^ 3) := by simp [Real.volume_Ioc]
    calc
      (ENNReal.ofReal 4 * ∫⁻ y in ball (0 : Space) (2 * R), ENNReal.ofReal (‖f y‖ ^ 3)) +
          ENNReal.ofReal (32 * C_ζ ^ 3) *
            ∫⁻ t in Ioc (0 : ℝ) 1,
              ∫⁻ y in ball (0 : Space) (2 * R), ENNReal.ofReal (t ^ 3 * ‖f (t • y)‖ ^ 3)
        ≤ ENNReal.ofReal 4 * ENNReal.ofReal (A ^ 3) +
            ENNReal.ofReal (32 * C_ζ ^ 3) * ENNReal.ofReal (A ^ 3) := by
          gcongr
      _ = ENNReal.ofReal ((4 + 32 * C_ζ ^ 3) * A ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_ofReal

/-! ## Compactly supported 3D divergence theorem and integrability on `B_R` -/

/-- Any function continuous on `B_R` that vanishes outside a closed subset `K ⊆ B_R`
is globally continuous, compactly supported, and integrable on `B_R`. -/
lemma continuous_of_continuousOn_ball_of_zero_off {E : Type*}
    [TopologicalSpace E] [Zero E] {g : Space → E} {K : Set Space} {R : ℝ}
    (hK_closed : IsClosed K) (hK_sub : K ⊆ ball (0 : Space) R)
    (hg_cont : ContinuousOn g (ball (0 : Space) R))
    (hg_zero : ∀ y ∉ K, g y = 0) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ ball (0 : Space) R
  · exact hg_cont.continuousAt (isOpen_ball.mem_nhds hy)
  · have hnotK : y ∉ K := fun h => hy (hK_sub h)
    have hev : g =ᶠ[𝓝 y] 0 := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hnotK] with z hz
      exact hg_zero z hz
    exact continuousAt_const.congr hev.symm

lemma integrable_of_continuousOn_ball_of_zero_off {E : Type*}
    [NormedAddCommGroup E] {g : Space → E} {K : Set Space} {R : ℝ}
    (hK_closed : IsClosed K) (hK_sub : K ⊆ ball (0 : Space) R)
    (hg_cont : ContinuousOn g (ball (0 : Space) R))
    (hg_zero : ∀ y ∉ K, g y = 0) :
    Integrable g volume := by
  have hcont := continuous_of_continuousOn_ball_of_zero_off hK_closed hK_sub hg_cont hg_zero
  have hcs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) R) ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnot
    have hyK : y ∉ K := fun h => hnot (ball_subset_closedBall (hK_sub h))
    exact hy (hg_zero y hyK)
  exact hcont.integrable_of_hasCompactSupport hcs

lemma contDiff_of_contDiffOn_ball_of_tsupport_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {X : Space → E} {R : ℝ}
    (hX : ContDiffOn ℝ n X (ball (0 : Space) R))
    (hsupp : tsupport X ⊆ ball (0 : Space) R) :
    ContDiff ℝ n X := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ ball (0 : Space) R
  · exact hX.contDiffAt (isOpen_ball.mem_nhds hy)
  · have hnot : y ∉ tsupport X := fun h => hy (hsupp h)
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq hnot

/-- Three-dimensional divergence theorem for `C¹` vector fields compactly supported in `B_R`:
`∫_{B_R} divV X = 0`. Proved directly from Mathlib's rectangular divergence theorem on `Fin 3 → ℝ`. -/
theorem setIntegral_ball_divV_eq_zero {X : Space → Space} {R : ℝ}
    (hR : 0 < R) (hX : ContDiffOn ℝ 1 X (ball (0 : Space) R))
    (hsupp : tsupport X ⊆ ball (0 : Space) R) :
    ∫ y in ball (0 : Space) R, divV X y = 0 := by
  have hX_glob : ContDiff ℝ 1 X :=
    contDiff_of_contDiffOn_ball_of_tsupport_subset hX hsupp
  have hdiv_zero_off : ∀ y ∉ tsupport X, divV X y = 0 := by
    intro y hy
    rw [notMem_tsupport_iff_eventuallyEq] at hy
    unfold divV
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [dx, hy.fderiv_eq]
  have hdiv_cont : Continuous (divV X) := by
    have hfd : Continuous (fderiv ℝ X) := hX_glob.continuous_fderiv (by decide)
    have h_each : ∀ i : Fin 3, Continuous (fun y => dx X i y i) := fun i =>
      ((coordCLM i).comp (ContinuousLinearMap.apply ℝ Space (direction i))).continuous.comp hfd
    have hsum_div : divV X = fun y => dx X 0 y 0 + dx X 1 y 1 + dx X 2 y 2 := by
      ext y
      simp [divV, Fin.sum_univ_three]
    rw [hsum_div]
    exact ((h_each 0).add (h_each 1)).add (h_each 2)
  have hdiv_zero_ball : ∀ y ∉ ball (0 : Space) R, divV X y = 0 :=
    fun y hy => hdiv_zero_off y (fun h => hy (hsupp h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_zero_ball]
  -- Transport from `Space = EuclideanSpace ℝ (Fin 3)` to `Fin 3 → ℝ`.
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  let M : ℝ := R + 1
  let a : Fin 3 → ℝ := fun _ => -M
  let b : Fin 3 → ℝ := fun _ => M
  have hle : a ≤ b := fun _ => by dsimp [a, b, M]; linarith
  have hcoord_le_norm : ∀ (v : Fin 3 → ℝ) (i : Fin 3), |v i| ≤ ‖(WithLp.toLp 2 v : Space)‖ := by
    intro v i
    have hsq : (v i) ^ 2 ≤ ‖(WithLp.toLp 2 v : Space)‖ ^ 2 := by
      rw [norm_sq_eq_sum_three]
      fin_cases i
      · dsimp; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      · dsimp; nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
      · dsimp; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have habs : |v i| ^ 2 ≤ ‖(WithLp.toLp 2 v : Space)‖ ^ 2 := by rwa [sq_abs]
    by_contra hlt
    have hlt' : ‖(WithLp.toLp 2 v : Space)‖ < |v i| := lt_of_not_ge hlt
    nlinarith [abs_nonneg (v i), norm_nonneg (WithLp.toLp 2 v : Space)]
  have hzero_box : ∀ v ∉ Icc a b, divV X (WithLp.toLp 2 v) = 0 := by
    intro v hv
    apply hdiv_zero_ball
    intro hball
    apply hv
    rw [mem_ball_zero_iff] at hball
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (abs_le.mp ((hcoord_le_norm v i).trans hball.le)).1
      dsimp [a, M]; linarith
    · have := (abs_le.mp ((hcoord_le_norm v i).trans hball.le)).2
      dsimp [b, M]; linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_box]
  let eLp : (Fin 3 → ℝ) →L[ℝ] Space :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let F : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i v => coordCLM i (X (eLp v))
  let F' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i v => fderiv ℝ (F i) v
  have hF_cd : ∀ i : Fin 3, ContDiff ℝ 1 (F i) := fun i =>
    (coordCLM i).contDiff.comp (hX_glob.comp eLp.contDiff)
  have hF_deriv : ∀ (i : Fin 3) (v : Fin 3 → ℝ), HasFDerivAt (F i) (F' i v) v := fun i v =>
    ((hF_cd i).differentiable (by decide) v).hasFDerivAt
  have hsum_eq : ∀ v : Fin 3 → ℝ,
      divV X (WithLp.toLp 2 v) = ∑ i : Fin 3, F' i v (Pi.single i 1) := by
    intro v
    unfold divV
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [F', F, dx]
    have hcomp1 : DifferentiableAt ℝ X (eLp v) := hX_glob.differentiable (by decide) (eLp v)
    have h1 : fderiv ℝ ((coordCLM i) ∘ X ∘ eLp) v =
        (coordCLM i).comp ((fderiv ℝ X (eLp v)).comp eLp) := by
      rw [fderiv_comp v (coordCLM i).differentiableAt (hcomp1.comp v eLp.differentiableAt),
        fderiv_comp v hcomp1 eLp.differentiableAt,
        (coordCLM i).fderiv, eLp.fderiv]
    change (dx X i (WithLp.toLp 2 v)) i = fderiv ℝ ((coordCLM i) ∘ X ∘ eLp) v (Pi.single i 1)
    rw [h1]
    rfl
  simp_rw [hsum_eq]
  have hInt_div : IntegrableOn (fun v : Fin 3 → ℝ => ∑ i : Fin 3, F' i v (Pi.single i 1))
      (Icc a b) volume := by
    have hcont_v : Continuous (fun v : Fin 3 → ℝ => ∑ i : Fin 3, F' i v (Pi.single i 1)) := by
      simp_rw [← hsum_eq]
      exact hdiv_cont.comp eLp.continuous
    exact hcont_v.continuousOn.integrableOn_compact isCompact_Icc
  rw [MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle F F'
    (∅ : Set (Fin 3 → ℝ)) countable_empty
    (fun i => (hF_cd i).continuous.continuousOn) (fun v _ i => hF_deriv i v) hInt_div]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hfront0 : ∀ x : Fin 2 → ℝ, F i (i.insertNth (b i) x) = 0 := by
    intro x
    let v : Fin 3 → ℝ := i.insertNth (b i) x
    have hvi : |v i| = R + 1 := by
      dsimp [v, b, M]
      rw [Fin.insertNth_apply_same, abs_of_pos (by linarith)]
    have hnorm : R + 1 ≤ ‖(WithLp.toLp 2 v : Space)‖ := by
      rw [← hvi]
      exact hcoord_le_norm v i
    have hnot : (WithLp.toLp 2 v : Space) ∉ tsupport X := by
      intro hmem
      have hb := mem_ball_zero_iff.mp (hsupp hmem)
      linarith
    have hX0 : X (WithLp.toLp 2 v) = 0 := image_eq_zero_of_notMem_tsupport hnot
    change coordCLM i (X (WithLp.toLp 2 v)) = 0
    simp [hX0]
  have hback0 : ∀ x : Fin 2 → ℝ, F i (i.insertNth (a i) x) = 0 := by
    intro x
    let v : Fin 3 → ℝ := i.insertNth (a i) x
    have hvi : |v i| = R + 1 := by
      dsimp [v, a, M]
      rw [Fin.insertNth_apply_same, abs_neg, abs_of_pos (by linarith)]
    have hnorm : R + 1 ≤ ‖(WithLp.toLp 2 v : Space)‖ := by
      rw [← hvi]
      exact hcoord_le_norm v i
    have hnot : (WithLp.toLp 2 v : Space) ∉ tsupport X := by
      intro hmem
      have hb := mem_ball_zero_iff.mp (hsupp hmem)
      linarith
    have hX0 : X (WithLp.toLp 2 v) = 0 := image_eq_zero_of_notMem_tsupport hnot
    change coordCLM i (X (WithLp.toLp 2 v)) = 0
    simp [hX0]
  simp [hfront0, hback0]

/-! ## Explicit 3D free heat evolution, harmonic correction setup, and remainder `w = V - e` -/

/-- Harmonic-corrected velocity `V = U + b`. -/
def correctedVelocity (U b : Velocity) : Velocity :=
  fun s y => U s y + b s y

/-- Remainder velocity `w = V - e` after solenoidal spatial extension of `f = U(-1)` and
free heat subtraction. -/
def localRemainder (U b : Velocity) (ζ : Space → ℝ) (R : ℝ) : Velocity :=
  fun s y =>
    correctedVelocity U b s y -
      heatEvolution (solenoidalExtension (U (-1)) ζ R) s y

lemma heatKernel_pos {τ : ℝ} (hτ : 0 < τ) (z : Space) : 0 < heatKernel τ z := by
  unfold heatKernel
  have h4π : 0 < 4 * Real.pi * τ := by positivity
  exact mul_pos (Real.rpow_pos_of_pos h4π _) (Real.exp_pos _)

lemma heatKernel_nonneg {τ : ℝ} (hτ : 0 < τ) (z : Space) : 0 ≤ heatKernel τ z :=
  (heatKernel_pos hτ z).le

@[simp]
lemma heatSemigroup_zero (g : Space → Space) (y : Space) :
    heatSemigroup 0 g y = g y := by
  simp [heatSemigroup]

@[simp]
lemma heatEvolution_neg_one (g : Space → Space) (y : Space) :
    heatEvolution g (-1) y = g y := by
  simp [heatEvolution, heatSemigroup]

/-- Verification that the explicit 3D Gaussian heat kernel integrates to `1` on `Space`. -/
theorem integral_heatKernel_eq_one {τ : ℝ} (hτ : 0 < τ) :
    ∫ z : Space, heatKernel τ z = 1 := by
  unfold heatKernel
  rw [integral_const_mul]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  let a : ℝ := (4 * τ)⁻¹
  have ha : 0 < a := by positivity
  have hprod : (fun v : Fin 3 → ℝ => Real.exp (- ‖(WithLp.toLp 2 v : Space)‖ ^ 2 / (4 * τ))) =
      fun v : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-a * (v i) ^ 2) := by
    ext v
    rw [norm_sq_eq_sum_three, Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  rw [hprod, integral_fintype_prod_volume_eq_prod (f := fun _ (x : ℝ) => Real.exp (-a * x ^ 2))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_gaussian a]
  have hπa : Real.pi / a = 4 * Real.pi * τ := by
    dsimp [a]
    field_simp
  rw [hπa]
  have h4π : 0 < 4 * Real.pi * τ := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h4π.le]
  rw [← Real.rpow_add h4π]
  norm_num

/-- Internal hypotheses from earlier in Section 6:
rescaled solenoidal velocity `U` critically bounded by `A` on `B_{2R} × [-1, 0]`,
double Riesz pressure `P₀` bounded in `L^∞_s L^{3/2}_y(B_R)` by `C_P A²`,
harmonic correction `b` satisfying `b(-1) = 0`, harmonic/solenoidal/curl-free properties,
estimate (6.1) on `B_R`, and corrected evolution equation (6.2) for `V = U + b` on `B_R`. -/
structure HarmonicCorrectionSetup (U : Velocity) (P₀ : Pressure) (b : Velocity)
    (R A C_P C_harm : ℝ) : Prop where
  U_smooth : smooth U (ball (0 : Space) (2 * R)) (Icc (-1) 0)
  U_solenoidal : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) (2 * R), divV (U s) y = 0
  U_critical : critical U (ball (0 : Space) (2 * R)) (Icc (-1) 0) A
  P₀_smooth : smooth P₀ (ball (0 : Space) R) (Icc (-1) 0)
  P₀_bound : ∀ s ∈ Icc (-1 : ℝ) 0,
    IntegrableOn (fun y => |P₀ s y| ^ (3 / 2 : ℝ)) (ball (0 : Space) R) volume ∧
      (∫ y in ball (0 : Space) R, |P₀ s y| ^ (3 / 2 : ℝ)) ≤ (C_P * A ^ 2) ^ (3 / 2 : ℝ)
  b_smooth : smooth b (ball (0 : Space) R) (Icc (-1) 0)
  b_init : ∀ y ∈ ball (0 : Space) R, b (-1) y = 0
  b_harmonic : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R, lap (b s) y = 0
  b_solenoidal : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R, divV (b s) y = 0
  b_curl_free : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R, curl (b s) y = 0
  harm_bound : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R,
    ‖b s y‖ + R * ‖fderiv ℝ (b s) y‖ ≤ C_harm * (A / R + A ^ 2 / R ^ 3)
  corrected_eq : ∀ s ∈ Ioo (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R,
    deriv (fun σ => correctedVelocity U b σ y) s - lap (correctedVelocity U b s) y =
      - divTensor (U s) (U s) y - grad (P₀ s) y

/-- The remainder `w = V - e` vanishes identically on `B_R` at the initial slice `s = -1`. -/
theorem localRemainder_init_eq_zero {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {ζ : Space → ℝ} {R A C_P C_harm : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm) :
    ∀ y ∈ ball (0 : Space) R, localRemainder U b ζ R (-1) y = 0 := by
  intro y hy
  have hf_smooth : ContDiffOn ℝ ∞ (U (-1)) (ball (0 : Space) (2 * R)) := by
    have hmap : MapsTo (fun z : Space => ((-1 : ℝ), z))
        (ball (0 : Space) (2 * R)) (Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) (2 * R)) :=
      fun z hz => ⟨by simp, hz⟩
    exact H.U_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap
  have hf_div : ∀ z ∈ ball (0 : Space) (2 * R), divV (U (-1)) z = 0 :=
    H.U_solenoidal (-1) (by simp)
  unfold localRemainder correctedVelocity
  rw [H.b_init y hy, add_zero, heatEvolution_neg_one,
    solenoidalExtension_eq_on_ball hR hζ hf_smooth hf_div y hy, sub_self]

/-! ## Scalar Young/Hölder inequalities and volume bounds for the energy estimate -/

lemma three_term_pow_three_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 3 ≤ 16 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  have h1 := add_pow_three_le_four_mul a (b + c) ha (by linarith)
  have h2 := add_pow_three_le_four_mul b c hb hc
  have h3 : (a + b + c) ^ 3 = (a + (b + c)) ^ 3 := by ring
  linarith [pow_nonneg ha 3, pow_nonneg hb 3, pow_nonneg hc 3]

lemma add_pow_six_le (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    (a + b) ^ 6 ≤ 32 * (a ^ 6 + b ^ 6) := by
  have hsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have hcube : ((a + b) ^ 2) ^ 3 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hsq 3
  have h4 := add_pow_three_le_four_mul (a ^ 2) (b ^ 2) (by positivity) (by positivity)
  calc
    (a + b) ^ 6 = ((a + b) ^ 2) ^ 3 := by ring
    _ ≤ 8 * (a ^ 2 + b ^ 2) ^ 3 := by linarith
    _ ≤ 8 * (4 * (a ^ 2) ^ 3 + 4 * (b ^ 2) ^ 3) := by linarith
    _ = 32 * (a ^ 6 + b ^ 6) := by ring

lemma sq_le_cube_div_add (a B : ℝ) (ha : 0 ≤ a) (hB : 0 < B) :
    a ^ 2 ≤ (2 / (3 * B)) * a ^ 3 + (1 / 3) * B ^ 2 := by
  have hpoly : 3 * B * a ^ 2 ≤ 2 * a ^ 3 + B ^ 3 := by
    have : 2 * a ^ 3 + B ^ 3 - 3 * B * a ^ 2 = (a - B) ^ 2 * (2 * a + B) := by ring
    nlinarith [sq_nonneg (a - B)]
  have hdiv : (3 * B * a ^ 2) / (3 * B) ≤ (2 * a ^ 3 + B ^ 3) / (3 * B) :=
    div_le_div_of_nonneg_right hpoly (by positivity)
  have hB0 : B ≠ 0 := hB.ne'
  calc
    a ^ 2 = (3 * B * a ^ 2) / (3 * B) := by field_simp
    _ ≤ (2 * a ^ 3 + B ^ 3) / (3 * B) := hdiv
    _ = (2 / (3 * B)) * a ^ 3 + (1 / 3) * B ^ 2 := by field_simp

lemma mul_le_rpow_three_halves_add_cube (p w : ℝ) (hp : 0 ≤ p) (hw : 0 ≤ w) :
    p * w ≤ (2 / 3 : ℝ) * p ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * w ^ 3 := by
  let u : ℝ := Real.sqrt p
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg p
  have hu2 : u ^ 2 = p := Real.sq_sqrt hp
  have hu3 : u ^ 3 = p ^ (3 / 2 : ℝ) := by
    dsimp [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp]
    norm_num
  have hpoly : 3 * (u ^ 2 * w) ≤ 2 * u ^ 3 + w ^ 3 := by
    have : 2 * u ^ 3 + w ^ 3 - 3 * (u ^ 2 * w) = (u - w) ^ 2 * (2 * u + w) := by ring
    nlinarith [sq_nonneg (u - w)]
  rw [← hu3, ← hu2]
  linarith

lemma mul_three_le_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (1 / 3 : ℝ) * (a ^ 3 + b ^ 3 + c ^ 3) := by
  have : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
      (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

lemma convection_young_pointwise (z u q M_Z A : ℝ)
    (_hz : 0 ≤ z) (hu : 0 ≤ u) (_hq : 0 ≤ q) (hMZ : 0 < M_Z) (hA : 0 < A) :
    z * u * q ≤
      (1 / 2 : ℝ) * q ^ 2 +
        (1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4) * z ^ 6 +
        (1 / 3 : ℝ) * (M_Z ^ 2 / A) * u ^ 3 := by
  have h1 : z * u * q ≤ (1 / 2 : ℝ) * q ^ 2 + (1 / 2 : ℝ) * (z ^ 2 * u ^ 2) := by
    nlinarith [sq_nonneg (q - z * u)]
  let X : ℝ := (z / M_Z) ^ 2
  let Y : ℝ := u / A
  have hX : 0 ≤ X := sq_nonneg _
  have hY : 0 ≤ Y := div_nonneg hu hA.le
  have h2 : 3 * (X * Y ^ 2) ≤ X ^ 3 + 2 * Y ^ 3 := by
    have : X ^ 3 + 2 * Y ^ 3 - 3 * (X * Y ^ 2) = (X - Y) ^ 2 * (X + 2 * Y) := by ring
    nlinarith [sq_nonneg (X - Y)]
  have hMZ0 : M_Z ≠ 0 := hMZ.ne'
  have hA0 : A ≠ 0 := hA.ne'
  have h3 : (1 / 2 : ℝ) * (z ^ 2 * u ^ 2) ≤
      (1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4) * z ^ 6 + (1 / 3 : ℝ) * (M_Z ^ 2 / A) * u ^ 3 := by
    have hscale : (1 / 2 : ℝ) * (M_Z ^ 2 * A ^ 2) * (X * Y ^ 2) = (1 / 2 : ℝ) * (z ^ 2 * u ^ 2) := by
      dsimp [X, Y]; field_simp
    have hrhs : (1 / 6 : ℝ) * (M_Z ^ 2 * A ^ 2) * (X ^ 3 + 2 * Y ^ 3) =
        (1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4) * z ^ 6 + (1 / 3 : ℝ) * (M_Z ^ 2 / A) * u ^ 3 := by
      dsimp [X, Y]; field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 / 6 : ℝ) * (M_Z ^ 2 * A ^ 2) by positivity)
    linarith
  linarith

lemma norm_fderiv_apply_le_norm_mul_sqrt_gradSq (w : Space → Space) (y v : Space) :
    ‖fderiv ℝ w y v‖ ≤ ‖v‖ * Real.sqrt (gradSq w y) := by
  have hgs_nn : 0 ≤ gradSq w y := by
    unfold gradSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [fderiv_apply_eq_sum_dx, Fin.sum_univ_three]
  have htri : ‖v 0 • dx w 0 y + v 1 • dx w 1 y + v 2 • dx w 2 y‖ ≤
      |v 0| * ‖dx w 0 y‖ + |v 1| * ‖dx w 1 y‖ + |v 2| * ‖dx w 2 y‖ := by
    calc
      ‖v 0 • dx w 0 y + v 1 • dx w 1 y + v 2 • dx w 2 y‖
        ≤ ‖v 0 • dx w 0 y + v 1 • dx w 1 y‖ + ‖v 2 • dx w 2 y‖ := norm_add_le _ _
      _ ≤ ‖v 0 • dx w 0 y‖ + ‖v 1 • dx w 1 y‖ + ‖v 2 • dx w 2 y‖ := by
          linarith [norm_add_le (v 0 • dx w 0 y) (v 1 • dx w 1 y)]
      _ = |v 0| * ‖dx w 0 y‖ + |v 1| * ‖dx w 1 y‖ + |v 2| * ‖dx w 2 y‖ := by
          simp [norm_smul]
  have hcs_sq : (|v 0| * ‖dx w 0 y‖ + |v 1| * ‖dx w 1 y‖ + |v 2| * ‖dx w 2 y‖) ^ 2 ≤
      (‖v‖ * Real.sqrt (gradSq w y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hgs_nn, norm_sq_eq_sum_three]
    unfold gradSq
    rw [Fin.sum_univ_three]
    have h0 : |v 0| ^ 2 = v 0 ^ 2 := sq_abs _
    have h1 : |v 1| ^ 2 = v 1 ^ 2 := sq_abs _
    have h2 : |v 2| ^ 2 = v 2 ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|v 0| * ‖dx w 1 y‖ - |v 1| * ‖dx w 0 y‖),
      sq_nonneg (|v 1| * ‖dx w 2 y‖ - |v 2| * ‖dx w 1 y‖),
      sq_nonneg (|v 2| * ‖dx w 0 y‖ - |v 0| * ‖dx w 2 y‖)]
  refine htri.trans ?_
  by_contra hlt
  have hlt' : ‖v‖ * Real.sqrt (gradSq w y) <
      |v 0| * ‖dx w 0 y‖ + |v 1| * ‖dx w 1 y‖ + |v 2| * ‖dx w 2 y‖ := lt_of_not_ge hlt
  have hnn1 : 0 ≤ |v 0| * ‖dx w 0 y‖ + |v 1| * ‖dx w 1 y‖ + |v 2| * ‖dx w 2 y‖ := by positivity
  have hnn2 : 0 ≤ ‖v‖ * Real.sqrt (gradSq w y) := by positivity
  nlinarith

lemma volume_real_ball (R : ℝ) (hR : 0 < R) :
    volume.real (ball (0 : Space) R) = (4 * Real.pi / 3) * R ^ 3 := by
  unfold Measure.real
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ## Harmonic correction and remainder `L³` / `L⁶` bounds on `B_R` -/

lemma slice_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {Ω : Set Space} {I : Set ℝ}
    (hv : smooth v Ω I) {s : ℝ} (hs : s ∈ I) :
    ContDiffOn ℝ ∞ (v s) Ω := by
  have hmap : MapsTo (fun y : Space => (s, y)) Ω (I ×ˢ Ω) := fun _ hy => ⟨hs, hy⟩
  exact hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap

/-- Pointwise bound `‖b(s, y)‖ ≤ 2 C_harm A / R` on `B_R` from (6.1) when `2 ≤ A ≤ R`. -/
lemma harmonic_norm_le {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {R A C_P C_harm : ℝ} (hA : 2 ≤ A) (hAR : A ≤ R) (hCharm : 0 ≤ C_harm)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) {y : Space} (hy : y ∈ ball (0 : Space) R) :
    ‖b s y‖ ≤ 2 * C_harm * (A / R) := by
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hhb := H.harm_bound s hs y hy
  have hgrad_nn : 0 ≤ R * ‖fderiv ℝ (b s) y‖ := mul_nonneg hR_pos.le (norm_nonneg _)
  have hAR3 : A ^ 2 / R ^ 3 ≤ A / R := by
    have hAR2 : A ≤ R ^ 2 := by nlinarith
    have h1 : A / R ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hAR2
    calc
      A ^ 2 / R ^ 3 = (A / R) * (A / R ^ 2) := by ring
      _ ≤ (A / R) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = A / R := mul_one _
  calc
    ‖b s y‖ ≤ ‖b s y‖ + R * ‖fderiv ℝ (b s) y‖ := le_add_of_nonneg_right hgrad_nn
    _ ≤ C_harm * (A / R + A ^ 2 / R ^ 3) := hhb
    _ ≤ C_harm * (A / R + A / R) :=
        mul_le_mul_of_nonneg_left (by linarith) hCharm
    _ = 2 * C_harm * (A / R) := by ring

/-- `L³(B_R)` bound on the harmonic correction `b` when `2 ≤ A ≤ R`. -/
theorem harmonic_cubeMass_le {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {R A C_P C_harm : ℝ} (hA : 2 ≤ A) (hAR : A ≤ R) (hCharm : 0 ≤ C_harm)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    IntegrableOn (fun y => ‖b s y‖ ^ 3) (ball (0 : Space) R) volume ∧
      cubeMass (b s) (ball (0 : Space) R) ≤ (32 * Real.pi / 3 * C_harm ^ 3) * A ^ 3 := by
  have hR_pos : 0 < R := by linarith
  have hb_cont : ContinuousOn (fun y => ‖b s y‖ ^ 3) (ball (0 : Space) R) :=
    ((slice_contDiffOn H.b_smooth hs).continuousOn.norm).pow 3
  have hconst_int : IntegrableOn (fun _ : Space => (2 * C_harm * (A / R)) ^ 3)
      (ball (0 : Space) R) volume :=
    integrableOn_const (by rw [EuclideanSpace.volume_ball_fin_three]; finiteness)
  have hb_int : IntegrableOn (fun y => ‖b s y‖ ^ 3) (ball (0 : Space) R) volume := by
    refine hconst_int.mono' (hb_cont.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (harmonic_norm_le hA hAR hCharm H hs hy) 3
  refine ⟨hb_int, ?_⟩
  unfold cubeMass
  calc
    ∫ y in ball (0 : Space) R, ‖b s y‖ ^ 3
      ≤ ∫ _ in ball (0 : Space) R, (2 * C_harm * (A / R)) ^ 3 :=
          setIntegral_mono_on hb_int hconst_int isOpen_ball.measurableSet fun y hy =>
            pow_le_pow_left₀ (norm_nonneg _) (harmonic_norm_le hA hAR hCharm H hs hy) 3
    _ = volume.real (ball (0 : Space) R) * (2 * C_harm * (A / R)) ^ 3 := by
          rw [setIntegral_const, smul_eq_mul]
    _ = (32 * Real.pi / 3 * C_harm ^ 3) * A ^ 3 := by
          rw [volume_real_ball R hR_pos]
          field_simp
          ring

/-- `L⁶(B_R)` bound `∫_{B_R} ‖b(s)‖⁶ ≤ C (A / √R)⁶` from (6.1). -/
theorem harmonic_l6_le {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {R A C_P C_harm : ℝ} (hA : 2 ≤ A) (hAR : A ≤ R) (hCharm : 0 ≤ C_harm)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    IntegrableOn (fun y => ‖b s y‖ ^ 6) (ball (0 : Space) R) volume ∧
      (∫ y in ball (0 : Space) R, ‖b s y‖ ^ 6) ≤
        (256 * Real.pi / 3 * C_harm ^ 6) * (A ^ 6 / R ^ 3) := by
  have hR_pos : 0 < R := by linarith
  have hb_cont : ContinuousOn (fun y => ‖b s y‖ ^ 6) (ball (0 : Space) R) :=
    ((slice_contDiffOn H.b_smooth hs).continuousOn.norm).pow 6
  have hconst_int : IntegrableOn (fun _ : Space => (2 * C_harm * (A / R)) ^ 6)
      (ball (0 : Space) R) volume :=
    integrableOn_const (by rw [EuclideanSpace.volume_ball_fin_three]; finiteness)
  have hb_int : IntegrableOn (fun y => ‖b s y‖ ^ 6) (ball (0 : Space) R) volume := by
    refine hconst_int.mono' (hb_cont.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (harmonic_norm_le hA hAR hCharm H hs hy) 6
  refine ⟨hb_int, ?_⟩
  calc
    ∫ y in ball (0 : Space) R, ‖b s y‖ ^ 6
      ≤ ∫ _ in ball (0 : Space) R, (2 * C_harm * (A / R)) ^ 6 :=
          setIntegral_mono_on hb_int hconst_int isOpen_ball.measurableSet fun y hy =>
            pow_le_pow_left₀ (norm_nonneg _) (harmonic_norm_le hA hAR hCharm H hs hy) 6
    _ = volume.real (ball (0 : Space) R) * (2 * C_harm * (A / R)) ^ 6 := by
          rw [setIntegral_const, smul_eq_mul]
    _ = (256 * Real.pi / 3 * C_harm ^ 6) * (A ^ 6 / R ^ 3) := by
          rw [volume_real_ball R hR_pos]
          field_simp
          ring

/-- `L³(B_R)` bound on the corrected velocity `V = U + b` for `2 ≤ A ≤ R`. -/
theorem correctedVelocity_cubeMass_le {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {R A C_P C_harm : ℝ} (hA : 2 ≤ A) (hAR : A ≤ R) (hCharm : 0 ≤ C_harm)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    IntegrableOn (fun y => ‖correctedVelocity U b s y‖ ^ 3) (ball (0 : Space) R) volume ∧
      cubeMass (correctedVelocity U b s) (ball (0 : Space) R) ≤
        (4 + 128 * Real.pi / 3 * C_harm ^ 3) * A ^ 3 := by
  have hR_pos : 0 < R := by linarith
  have hsub : ball (0 : Space) R ⊆ ball (0 : Space) (2 * R) :=
    ball_subset_ball (by linarith)
  have hU_int : IntegrableOn (fun y => ‖U s y‖ ^ 3) (ball (0 : Space) R) volume :=
    (H.U_critical s hs).1.mono_set hsub
  have hU_mass : cubeMass (U s) (ball (0 : Space) R) ≤ A ^ 3 :=
    (setIntegral_mono_set (H.U_critical s hs).1 (ae_of_all _ fun _ => by positivity)
      (ae_of_all _ fun _ hy => hsub hy)).trans (H.U_critical s hs).2
  obtain ⟨hb_int, hb_mass⟩ := harmonic_cubeMass_le hA hAR hCharm H hs
  have hV_cont : ContinuousOn (fun y => ‖correctedVelocity U b s y‖ ^ 3) (ball (0 : Space) R) :=
    ((((slice_contDiffOn H.U_smooth hs).mono hsub).add
      (slice_contDiffOn H.b_smooth hs)).continuousOn.norm).pow 3
  have hrhs_int : IntegrableOn (fun y => 4 * ‖U s y‖ ^ 3 + 4 * ‖b s y‖ ^ 3)
      (ball (0 : Space) R) volume :=
    (hU_int.const_mul 4).add (hb_int.const_mul 4)
  have hpt : ∀ y ∈ ball (0 : Space) R,
      ‖correctedVelocity U b s y‖ ^ 3 ≤ 4 * ‖U s y‖ ^ 3 + 4 * ‖b s y‖ ^ 3 := by
    intro y _
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U s y) (b s y)) 3).trans
      (add_pow_three_le_four_mul _ _ (norm_nonneg _) (norm_nonneg _))
  have hV_int : IntegrableOn (fun y => ‖correctedVelocity U b s y‖ ^ 3)
      (ball (0 : Space) R) volume := by
    refine hrhs_int.mono' (hV_cont.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt y hy
  refine ⟨hV_int, ?_⟩
  unfold cubeMass at *
  have hle := setIntegral_mono_on hV_int hrhs_int isOpen_ball.measurableSet hpt
  rw [integral_add (hU_int.const_mul 4) (hb_int.const_mul 4),
    integral_const_mul, integral_const_mul] at hle
  linarith

/-- `L³(B_R)` bound on the remainder `w = V - e` for `2 ≤ A ≤ R`. -/
theorem localRemainder_cubeMass_le {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {ζ : Space → ℝ} {R A C_P C_harm C_ζ C_heat : ℝ}
    (hA : 2 ≤ A) (hAR : A ≤ R) (hCharm : 0 ≤ C_harm) (hC_ζ : 0 ≤ C_ζ)
    (hζ : IsSliceCutoff ζ) (hgrad_ζ : ∀ z, ‖grad ζ z‖ ≤ C_ζ)
    (H_heat : HeatSemigroupTextbook C_heat)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    IntegrableOn (fun y => ‖localRemainder U b ζ R s y‖ ^ 3) (ball (0 : Space) R) volume ∧
      cubeMass (localRemainder U b ζ R s) (ball (0 : Space) R) ≤
        16 * (1 + 32 * Real.pi / 3 * C_harm ^ 3 + (4 + 32 * C_ζ ^ 3)) * A ^ 3 := by
  have hR_pos : 0 < R := by linarith
  have hsub : ball (0 : Space) R ⊆ ball (0 : Space) (2 * R) :=
    ball_subset_ball (by linarith)
  have hf_smooth : ContDiffOn ℝ ∞ (U (-1)) (ball (0 : Space) (2 * R)) :=
    slice_contDiffOn H.U_smooth (by simp)
  have hf_div : ∀ z ∈ ball (0 : Space) (2 * R), divV (U (-1)) z = 0 :=
    H.U_solenoidal (-1) (by simp)
  have hf_crit := H.U_critical (-1) (by simp)
  let f_ext := solenoidalExtension (U (-1)) ζ R
  have hfext_cd : ContDiff ℝ ∞ f_ext := contDiff_solenoidalExtension hR_pos hζ hf_smooth
  have hfext_cs : HasCompactSupport f_ext := hasCompactSupport_solenoidalExtension (f := U (-1)) hR_pos hζ
  have hfext_mass : cubeMass f_ext univ ≤ (4 + 32 * C_ζ ^ 3) * A ^ 3 :=
    cubeMass_solenoidalExtension_le hR_pos (by linarith) hC_ζ hζ hgrad_ζ
      hf_smooth hf_div hf_crit.1 hf_crit.2
  have hs1 : 0 ≤ s + 1 := by linarith [hs.1]
  obtain ⟨he_int_univ, he_mass_univ⟩ := H_heat.l3_contraction f_ext hfext_cd hfext_cs (s + 1) hs1
  have he_int : IntegrableOn (fun y => ‖heatEvolution f_ext s y‖ ^ 3)
      (ball (0 : Space) R) volume := he_int_univ.integrableOn
  have he_mass : cubeMass (heatEvolution f_ext s) (ball (0 : Space) R) ≤
      (4 + 32 * C_ζ ^ 3) * A ^ 3 := by
    refine (setIntegral_mono_set he_int_univ.integrableOn
      (ae_of_all _ fun _ => by positivity)
      (ae_of_all _ fun _ _ => mem_univ _)).trans (he_mass_univ.trans hfext_mass)
  have hU_int : IntegrableOn (fun y => ‖U s y‖ ^ 3) (ball (0 : Space) R) volume :=
    (H.U_critical s hs).1.mono_set hsub
  have hU_mass : cubeMass (U s) (ball (0 : Space) R) ≤ A ^ 3 :=
    (setIntegral_mono_set (H.U_critical s hs).1 (ae_of_all _ fun _ => by positivity)
      (ae_of_all _ fun _ hy => hsub hy)).trans (H.U_critical s hs).2
  obtain ⟨hb_int, hb_mass⟩ := harmonic_cubeMass_le hA hAR hCharm H hs
  have hw_smooth : ContDiffOn ℝ ∞ (localRemainder U b ζ R s) (ball (0 : Space) R) :=
    (((slice_contDiffOn H.U_smooth hs).mono hsub).add (slice_contDiffOn H.b_smooth hs)).sub
      ((slice_contDiffOn (H_heat.evolution_smooth f_ext hfext_cd hfext_cs) hs).mono
        (subset_univ _))
  have hw_cont : ContinuousOn (fun y => ‖localRemainder U b ζ R s y‖ ^ 3) (ball (0 : Space) R) :=
    (hw_smooth.continuousOn.norm).pow 3
  have hrhs_int : IntegrableOn
      (fun y => 16 * (‖U s y‖ ^ 3 + ‖b s y‖ ^ 3 + ‖heatEvolution f_ext s y‖ ^ 3))
      (ball (0 : Space) R) volume :=
    ((hU_int.add hb_int).add he_int).const_mul 16
  have hpt : ∀ y ∈ ball (0 : Space) R,
      ‖localRemainder U b ζ R s y‖ ^ 3 ≤
        16 * (‖U s y‖ ^ 3 + ‖b s y‖ ^ 3 + ‖heatEvolution f_ext s y‖ ^ 3) := by
    intro y _
    unfold localRemainder correctedVelocity
    have htri : ‖U s y + b s y - heatEvolution f_ext s y‖ ≤
        ‖U s y‖ + ‖b s y‖ + ‖heatEvolution f_ext s y‖ := by
      linarith [norm_sub_le (U s y + b s y) (heatEvolution f_ext s y),
        norm_add_le (U s y) (b s y)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 3).trans
      (three_term_pow_three_le _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
  have hw_int : IntegrableOn (fun y => ‖localRemainder U b ζ R s y‖ ^ 3)
      (ball (0 : Space) R) volume := by
    refine hrhs_int.mono' (hw_cont.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt y hy
  refine ⟨hw_int, ?_⟩
  unfold cubeMass at *
  have hUb_int : IntegrableOn (fun y => ‖U s y‖ ^ 3 + ‖b s y‖ ^ 3)
      (ball (0 : Space) R) volume := hU_int.add hb_int
  have hle := setIntegral_mono_on hw_int hrhs_int isOpen_ball.measurableSet hpt
  rw [integral_const_mul, integral_add hUb_int he_int,
    integral_add hU_int hb_int] at hle
  linarith

/-! ## Remainder PDE, spatial integration by parts, and instantaneous energy inequality -/

lemma dx_inner {F G : Space → Space} {x : Space}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (i : Fin 3) :
    dx (fun y => inner ℝ (F y) (G y)) i x =
      inner ℝ (dx F i x) (G x) + inner ℝ (F x) (dx G i x) := by
  have heq : (fun y => inner ℝ (F y) (G y)) =
      fun y => (F y 0 * G y 0 + F y 1 * G y 1) + F y 2 * G y 2 := by
    ext y
    rw [inner_eq_sum_three]
  rw [heq]
  have hm0 : DifferentiableAt ℝ (fun y => F y 0 * G y 0) x := (diff_coord hF 0).mul (diff_coord hG 0)
  have hm1 : DifferentiableAt ℝ (fun y => F y 1 * G y 1) x := (diff_coord hF 1).mul (diff_coord hG 1)
  have hm2 : DifferentiableAt ℝ (fun y => F y 2 * G y 2) x := (diff_coord hF 2).mul (diff_coord hG 2)
  have hm01 : DifferentiableAt ℝ (fun y => F y 0 * G y 0 + F y 1 * G y 1) x := hm0.add hm1
  rw [dx_add hm01 hm2, dx_add hm0 hm1,
    dx_mul (diff_coord hF 0) (diff_coord hG 0),
    dx_mul (diff_coord hF 1) (diff_coord hG 1),
    dx_mul (diff_coord hF 2) (diff_coord hG 2)]
  simp only [dx_coord hF, dx_coord hG, inner_eq_sum_three]
  ring

lemma dx_norm_sq {F : Space → Space} {x : Space}
    (hF : DifferentiableAt ℝ F x) (i : Fin 3) :
    dx (fun y => ‖F y‖ ^ 2) i x = 2 * inner ℝ (dx F i x) (F x) := by
  have heq : (fun y => ‖F y‖ ^ 2) = fun y => inner ℝ (F y) (F y) := by
    ext y
    exact (real_inner_self_eq_norm_sq (F y)).symm
  rw [heq, dx_inner hF hF i, real_inner_comm (F x) (dx F i x)]
  ring

lemma divV_add {F G : Space → Space} {x : Space}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divV (fun y => F y + G y) x = divV F x + divV G x := by
  unfold divV
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_add hF hG]
  rfl

lemma divV_sub {F G : Space → Space} {x : Space}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divV (fun y => F y - G y) x = divV F x - divV G x := by
  unfold divV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_sub hF hG]
  rfl

lemma divV_smul {φ : Space → ℝ} {F : Space → Space} {x : Space}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    divV (fun y => φ y • F y) x = inner ℝ (F x) (grad φ x) + φ x * divV F x := by
  unfold divV
  rw [inner_eq_sum_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [dx_smul hφ hF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad_apply]
  ring

lemma lap_add {F G : Space → Space} {x : Space}
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    lap (fun y => F y + G y) x = lap F x + lap G x := by
  unfold lap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨U₁, hU₁_nhds, hF_U₁⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U₂, hU₂_nhds, hG_U₂⟩ := hG.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds hU₂_nhds) with ⟨W, hW_sub, hW_open, hxW⟩
  have hev : dx (fun y => F y + G y) i =ᶠ[𝓝 x] fun y => dx F i y + dx G i y := by
    filter_upwards [hW_open.mem_nhds hxW] with z hz
    have hFz : DifferentiableAt ℝ F z :=
      ((hF_U₁ z (hW_sub hz).1).contDiffAt (Filter.mem_of_superset (hW_open.mem_nhds hz)
        (fun w hw => (hW_sub hw).1))).differentiableAt (by decide)
    have hGz : DifferentiableAt ℝ G z :=
      ((hG_U₂ z (hW_sub hz).2).contDiffAt (Filter.mem_of_superset (hW_open.mem_nhds hz)
        (fun w hw => (hW_sub hw).2))).differentiableAt (by decide)
    exact dx_add hFz hGz i
  have hdxF_diff : DifferentiableAt ℝ (dx F i) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ F) x := hF.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.contDiffAt.comp x
      hfd).differentiableAt (by decide)
  have hdxG_diff : DifferentiableAt ℝ (dx G i) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ G) x := hG.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.contDiffAt.comp x
      hfd).differentiableAt (by decide)
  dsimp [dx]
  rw [hev.fderiv_eq]
  exact dx_add hdxF_diff hdxG_diff i

lemma lap_sub {F G : Space → Space} {x : Space}
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    lap (fun y => F y - G y) x = lap F x - lap G x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨U₁, hU₁_nhds, hF_U₁⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U₂, hU₂_nhds, hG_U₂⟩ := hG.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds hU₂_nhds) with ⟨W, hW_sub, hW_open, hxW⟩
  have hev : dx (fun y => F y - G y) i =ᶠ[𝓝 x] fun y => dx F i y - dx G i y := by
    filter_upwards [hW_open.mem_nhds hxW] with z hz
    have hFz : DifferentiableAt ℝ F z :=
      ((hF_U₁ z (hW_sub hz).1).contDiffAt (Filter.mem_of_superset (hW_open.mem_nhds hz)
        (fun w hw => (hW_sub hw).1))).differentiableAt (by decide)
    have hGz : DifferentiableAt ℝ G z :=
      ((hG_U₂ z (hW_sub hz).2).contDiffAt (Filter.mem_of_superset (hW_open.mem_nhds hz)
        (fun w hw => (hW_sub hw).2))).differentiableAt (by decide)
    exact dx_sub hFz hGz i
  have hdxF_diff : DifferentiableAt ℝ (dx F i) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ F) x := hF.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.contDiffAt.comp x
      hfd).differentiableAt (by decide)
  have hdxG_diff : DifferentiableAt ℝ (dx G i) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ G) x := hG.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.contDiffAt.comp x
      hfd).differentiableAt (by decide)
  dsimp [dx]
  rw [hev.fderiv_eq]
  exact dx_sub hdxF_diff hdxG_diff i

/-- Space-time smoothness of the remainder `w = V - e` on `[-1, 0] × B_R`. -/
theorem localRemainder_smooth {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {ζ : Space → ℝ} {R A C_P C_harm C_heat : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ)
    (H_heat : HeatSemigroupTextbook C_heat)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm) :
    smooth (localRemainder U b ζ R) (ball (0 : Space) R) (Icc (-1) 0) := by
  have hsub : Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) R ⊆
      Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) (2 * R) :=
    Set.prod_mono Subset.rfl (ball_subset_ball (by linarith))
  have hf_smooth : ContDiffOn ℝ ∞ (U (-1)) (ball (0 : Space) (2 * R)) :=
    slice_contDiffOn H.U_smooth (by simp)
  let f_ext := solenoidalExtension (U (-1)) ζ R
  have he_smooth := H_heat.evolution_smooth f_ext
    (contDiff_solenoidalExtension hR hζ hf_smooth)
    (hasCompactSupport_solenoidalExtension (f := U (-1)) hR hζ)
  exact ((H.U_smooth.mono hsub).add H.b_smooth).sub
    (he_smooth.mono (Set.prod_mono Subset.rfl (subset_univ _)))

/-- Zero divergence of the remainder `w = V - e` on `B_R × [-1, 0]`. -/
theorem localRemainder_solenoidal {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {ζ : Space → ℝ} {R A C_P C_harm C_heat : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ)
    (H_heat : HeatSemigroupTextbook C_heat)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm) :
    ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R,
      divV (localRemainder U b ζ R s) y = 0 := by
  intro s hs y hy
  have hy2 : y ∈ ball (0 : Space) (2 * R) := ball_subset_ball (by linarith) hy
  have hf_smooth : ContDiffOn ℝ ∞ (U (-1)) (ball (0 : Space) (2 * R)) :=
    slice_contDiffOn H.U_smooth (by simp)
  let f_ext := solenoidalExtension (U (-1)) ζ R
  have hfext_cd := contDiff_solenoidalExtension hR hζ hf_smooth
  have hfext_cs := hasCompactSupport_solenoidalExtension (f := U (-1)) hR hζ
  have hfext_div := divV_solenoidalExtension_eq_zero hR hζ hf_smooth
  have he_smooth := H_heat.evolution_smooth f_ext hfext_cd hfext_cs
  have hU_diff : DifferentiableAt ℝ (U s) y :=
    ((slice_contDiffOn H.U_smooth hs).contDiffAt (isOpen_ball.mem_nhds hy2)).differentiableAt
      (by simp)
  have hb_diff : DifferentiableAt ℝ (b s) y :=
    ((slice_contDiffOn H.b_smooth hs).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)
  have he_diff : DifferentiableAt ℝ (heatEvolution f_ext s) y :=
    ((slice_contDiffOn he_smooth hs).contDiffAt Filter.univ_mem).differentiableAt (by simp)
  have hUb_diff : DifferentiableAt ℝ (fun z => U s z + b s z) y := hU_diff.add hb_diff
  have he_diff' : DifferentiableAt ℝ
      (heatEvolution (solenoidalExtension (U (-1)) ζ R) s) y := he_diff
  unfold localRemainder correctedVelocity
  rw [divV_sub hUb_diff he_diff', divV_add hU_diff hb_diff,
    H.U_solenoidal s hs y hy2, H.b_solenoidal s hs y hy,
    H_heat.evolution_solenoidal (solenoidalExtension (U (-1)) ζ R) hfext_cd hfext_cs hfext_div s hs y]
  ring

/-- Evolution equation for `w = V - e` on `(-1, 0) × B_R`:
`∂_s w - Δ w = -(U · ∇) U - ∇ P₀`. -/
theorem localRemainder_pde {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {ζ : Space → ℝ} {R A C_P C_harm C_heat : ℝ}
    (hR : 0 < R) (hζ : IsSliceCutoff ζ)
    (H_heat : HeatSemigroupTextbook C_heat)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm) :
    ∀ s ∈ Ioo (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R,
      deriv (fun σ => localRemainder U b ζ R σ y) s - lap (localRemainder U b ζ R s) y =
        - fderiv ℝ (U s) y (U s y) - grad (P₀ s) y := by
  intro s hs y hy
  have hs_cc : s ∈ Icc (-1 : ℝ) 0 := Ioo_subset_Icc_self hs
  have hy2 : y ∈ ball (0 : Space) (2 * R) := ball_subset_ball (by linarith) hy
  have hf_smooth : ContDiffOn ℝ ∞ (U (-1)) (ball (0 : Space) (2 * R)) :=
    slice_contDiffOn H.U_smooth (by simp)
  let f_ext := solenoidalExtension (U (-1)) ζ R
  have hfext_cd := contDiff_solenoidalExtension hR hζ hf_smooth
  have hfext_cs := hasCompactSupport_solenoidalExtension (f := U (-1)) hR hζ
  have he_smooth := H_heat.evolution_smooth f_ext hfext_cd hfext_cs
  have hV_smooth : smooth (correctedVelocity U b) (ball (0 : Space) R) (Icc (-1) 0) :=
    (H.U_smooth.mono (Set.prod_mono Subset.rfl (ball_subset_ball (by linarith)))).add H.b_smooth
  have hV_t_diff : DifferentiableAt ℝ (fun σ => correctedVelocity U b σ y) s := by
    have hmap : MapsTo (fun σ : ℝ => (σ, y)) (Ioo (-1 : ℝ) 0)
        (Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) R) :=
      fun σ hσ => ⟨Ioo_subset_Icc_self hσ, hy⟩
    have hcd : ContDiffOn ℝ ∞ (fun σ : ℝ => correctedVelocity U b σ y) (Ioo (-1 : ℝ) 0) :=
      hV_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmap
    exact (hcd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have he_t_diff : DifferentiableAt ℝ (fun σ => heatEvolution f_ext σ y) s := by
    have hmap : MapsTo (fun σ : ℝ => (σ, y)) (Ioo (-1 : ℝ) 0)
        (Icc (-1 : ℝ) 0 ×ˢ (univ : Set Space)) :=
      fun σ hσ => ⟨Ioo_subset_Icc_self hσ, mem_univ y⟩
    have hcd : ContDiffOn ℝ ∞ (fun σ : ℝ => heatEvolution f_ext σ y) (Ioo (-1 : ℝ) 0) :=
      he_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmap
    exact (hcd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hderiv_sub : deriv (fun σ => localRemainder U b ζ R σ y) s =
      deriv (fun σ => correctedVelocity U b σ y) s - deriv (fun σ => heatEvolution f_ext σ y) s := by
    change deriv ((fun σ => correctedVelocity U b σ y) - (fun σ => heatEvolution f_ext σ y)) s = _
    exact (hV_t_diff.hasDerivAt.sub he_t_diff.hasDerivAt).deriv
  have hV_y_cd2 : ContDiffAt ℝ 2 (correctedVelocity U b s) y :=
    ((slice_contDiffOn hV_smooth hs_cc).contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
  have he_y_cd2 : ContDiffAt ℝ 2 (heatEvolution f_ext s) y :=
    ((slice_contDiffOn he_smooth hs_cc).contDiffAt Filter.univ_mem).of_le (by simp)
  have hlap_sub : lap (localRemainder U b ζ R s) y =
      lap (correctedVelocity U b s) y - lap (heatEvolution f_ext s) y :=
    lap_sub hV_y_cd2 he_y_cd2
  have hU_y_diff : DifferentiableAt ℝ (U s) y :=
    ((slice_contDiffOn H.U_smooth hs_cc).contDiffAt (isOpen_ball.mem_nhds hy2)).differentiableAt
      (by simp)
  rw [hderiv_sub, hlap_sub, H_heat.evolution_pde f_ext hfext_cd hfext_cs s hs y]
  have hcorr := H.corrected_eq s hs y hy
  rw [divTensor_eq_fderiv_of_divV_eq_zero hU_y_diff hU_y_diff (H.U_solenoidal s hs_cc y hy2)] at hcorr
  calc
    deriv (fun σ => correctedVelocity U b σ y) s - lap (heatEvolution f_ext s) y -
        (lap (correctedVelocity U b s) y - lap (heatEvolution f_ext s) y)
      = deriv (fun σ => correctedVelocity U b σ y) s - lap (correctedVelocity U b s) y := by abel
    _ = - fderiv ℝ (U s) y (U s y) - grad (P₀ s) y := hcorr

/-- Spatial flux vector field whose divergence captures all integration-by-parts boundary terms
when testing `w = V - e` against `χ² w` on `B_R`. -/
def energyFluxField (χ : Space → ℝ) (U w Z : Space → Space) (p : Space → ℝ) (y : Space) : Space :=
  (∑ i : Fin 3,
      (χ y ^ 2 * inner ℝ (w y) (dx w i y) - ‖w y‖ ^ 2 * χ y * dx χ i y) • direction i) -
    (χ y ^ 2 * ((1 / 2 : ℝ) * ‖w y‖ ^ 2 + inner ℝ (Z y) (w y))) • U y -
    (p y * χ y ^ 2) • w y

/-- Pointwise divergence identity for testing `∂_s w - Δ w = -(U · ∇) U - ∇ P₀` by `χ² w`,
splitting the advected field `U = w + Z` (with `Z = e - b`) and using `divV U = divV w = 0`. -/
lemma energyFluxField_divV_identity {χ : Space → ℝ} {U w Z : Space → Space} {p : Space → ℝ}
    {dt_w : Space} {y : Space}
    (hχ : ContDiffAt ℝ 2 χ y) (hU : DifferentiableAt ℝ U y)
    (hw : ContDiffAt ℝ 2 w y) (hZ : DifferentiableAt ℝ Z y) (hp : DifferentiableAt ℝ p y)
    (hdivU : divV U y = 0) (hdivw : divV w y = 0) (_hU_split : U y = w y + Z y)
    (hU_fderiv_split : fderiv ℝ U y (U y) = fderiv ℝ w y (U y) + fderiv ℝ Z y (U y))
    (hpde : dt_w - lap w y = - fderiv ℝ U y (U y) - grad p y) :
    χ y ^ 2 * inner ℝ dt_w (w y) + χ y ^ 2 * gradSq w y =
      divV (energyFluxField χ U w Z p) y +
        ‖w y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y) +
        2 * χ y * p y * inner ℝ (grad χ y) (w y) +
        χ y * inner ℝ (U y) (grad χ y) * (‖w y‖ ^ 2 + 2 * inner ℝ (Z y) (w y)) +
        χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ w y (U y)) := by
  have hχ1 : DifferentiableAt ℝ χ y := hχ.differentiableAt (by decide)
  have hw1 : DifferentiableAt ℝ w y := hw.differentiableAt (by decide)
  have hdxχ_diff : ∀ i : Fin 3, DifferentiableAt ℝ (dx χ i) y := fun i => by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ χ) y := hχ.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.contDiffAt.comp y
      hfd).differentiableAt (by decide)
  have hdxw_diff : ∀ i : Fin 3, DifferentiableAt ℝ (dx w i) y := fun i => by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ w) y := hw.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.contDiffAt.comp y
      hfd).differentiableAt (by decide)
  let c_lap : Fin 3 → Space → ℝ := fun i z =>
    χ z ^ 2 * inner ℝ (w z) (dx w i z) - ‖w z‖ ^ 2 * χ z * dx χ i z
  have hclap_diff : ∀ i : Fin 3, DifferentiableAt ℝ (c_lap i) y := fun i => by
    dsimp [c_lap]
    have h1 : DifferentiableAt ℝ (fun z => χ z ^ 2) y := by
      have : (fun z => χ z ^ 2) = fun z => χ z * χ z := by ext z; ring
      rw [this]; exact hχ1.mul hχ1
    have h2 : DifferentiableAt ℝ (fun z => inner ℝ (w z) (dx w i z)) y := by
      have heq : (fun z => inner ℝ (w z) (dx w i z)) =
          fun z => (w z 0 * dx w i z 0 + w z 1 * dx w i z 1) + w z 2 * dx w i z 2 := by
        ext z; rw [inner_eq_sum_three]
      rw [heq]
      exact (((diff_coord hw1 0).mul (diff_coord (hdxw_diff i) 0)).add
        ((diff_coord hw1 1).mul (diff_coord (hdxw_diff i) 1))).add
        ((diff_coord hw1 2).mul (diff_coord (hdxw_diff i) 2))
    have h3 : DifferentiableAt ℝ (fun z => ‖w z‖ ^ 2) y := by
      have heq : (fun z => ‖w z‖ ^ 2) = fun z => (w z 0 * w z 0 + w z 1 * w z 1) + w z 2 * w z 2 := by
        ext z; rw [norm_sq_eq_sum_three]; ring
      rw [heq]
      exact (((diff_coord hw1 0).mul (diff_coord hw1 0)).add
        ((diff_coord hw1 1).mul (diff_coord hw1 1))).add
        ((diff_coord hw1 2).mul (diff_coord hw1 2))
    exact (h1.mul h2).sub ((h3.mul hχ1).mul (hdxχ_diff i))
  let X_lap : Space → Space := fun z => ∑ i : Fin 3, (c_lap i z) • direction i
  have hXlap_diff : DifferentiableAt ℝ X_lap y := by
    rw [differentiableAt_space_iff]
    intro j
    have heq : (fun z => X_lap z j) = c_lap j := by
      ext z; dsimp [X_lap]; rw [Fin.sum_univ_three]; fin_cases j <;> simp [direction_apply]
    rw [heq]; exact hclap_diff j
  have hdiv_Xlap : divV X_lap y =
      χ y ^ 2 * gradSq w y + χ y ^ 2 * inner ℝ (w y) (lap w y) -
        ‖w y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y) := by
    unfold divV gradSq lap
    rw [norm_sq_eq_sum_three (grad χ y)]
    simp only [grad_apply]
    have hcoord_Xlap : ∀ i : Fin 3, dx X_lap i y i = dx (c_lap i) i y := by
      intro i
      rw [← dx_coord hXlap_diff i i]
      have heq : (fun z => X_lap z i) = c_lap i := by
        ext z; dsimp [X_lap]; rw [Fin.sum_univ_three]; fin_cases i <;> simp [direction_apply]
      rw [heq]
    have h_each : ∀ i : Fin 3, dx (c_lap i) i y =
        χ y ^ 2 * ‖dx w i y‖ ^ 2 + χ y ^ 2 * inner ℝ (w y) (dx (dx w i) i y) -
          ‖w y‖ ^ 2 * ((dx χ i y) ^ 2 + χ y * dx (dx χ i) i y) := by
      intro i
      dsimp [c_lap]
      have hχ2 : DifferentiableAt ℝ (fun z => χ z ^ 2) y := by
        have : (fun z => χ z ^ 2) = fun z => χ z * χ z := by ext z; ring
        rw [this]; exact hχ1.mul hχ1
      have hdx_χ2 : dx (fun z => χ z ^ 2) i y = 2 * χ y * dx χ i y := by
        have : (fun z => χ z ^ 2) = fun z => χ z * χ z := by ext z; ring
        rw [this, dx_mul hχ1 hχ1]; ring
      have hin_diff : DifferentiableAt ℝ (fun z => inner ℝ (w z) (dx w i z)) y := by
        have heq : (fun z => inner ℝ (w z) (dx w i z)) =
            fun z => (w z 0 * dx w i z 0 + w z 1 * dx w i z 1) + w z 2 * dx w i z 2 := by
          ext z; rw [inner_eq_sum_three]
        rw [heq]
        exact (((diff_coord hw1 0).mul (diff_coord (hdxw_diff i) 0)).add
          ((diff_coord hw1 1).mul (diff_coord (hdxw_diff i) 1))).add
          ((diff_coord hw1 2).mul (diff_coord (hdxw_diff i) 2))
      have hw2_diff : DifferentiableAt ℝ (fun z => ‖w z‖ ^ 2) y := by
        have heq : (fun z => ‖w z‖ ^ 2) =
            fun z => (w z 0 * w z 0 + w z 1 * w z 1) + w z 2 * w z 2 := by
          ext z; rw [norm_sq_eq_sum_three]; ring
        rw [heq]
        exact (((diff_coord hw1 0).mul (diff_coord hw1 0)).add
          ((diff_coord hw1 1).mul (diff_coord hw1 1))).add
          ((diff_coord hw1 2).mul (diff_coord hw1 2))
      have hp_lhs : DifferentiableAt ℝ (fun z => χ z ^ 2 * inner ℝ (w z) (dx w i z)) y :=
        hχ2.mul hin_diff
      have hp_w2χ : DifferentiableAt ℝ (fun z => ‖w z‖ ^ 2 * χ z) y := hw2_diff.mul hχ1
      have hp_rhs : DifferentiableAt ℝ (fun z => ‖w z‖ ^ 2 * χ z * dx χ i z) y :=
        hp_w2χ.mul (hdxχ_diff i)
      rw [dx_sub hp_lhs hp_rhs,
        dx_mul hχ2 hin_diff, dx_mul hp_w2χ (hdxχ_diff i),
        dx_mul hw2_diff hχ1, hdx_χ2, dx_inner hw1 (hdxw_diff i), dx_norm_sq hw1,
        real_inner_self_eq_norm_sq, real_inner_comm (dx w i y) (w y)]
      ring
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [hcoord_Xlap 0, hcoord_Xlap 1, hcoord_Xlap 2, h_each 0, h_each 1, h_each 2,
      inner_add_right, inner_add_right]
    ring
  -- Convection flux term:
  let φ_conv : Space → ℝ := fun z => χ z ^ 2 * ((1 / 2 : ℝ) * ‖w z‖ ^ 2 + inner ℝ (Z z) (w z))
  have hχ2_diff : DifferentiableAt ℝ (fun z => χ z ^ 2) y := by
    have : (fun z => χ z ^ 2) = fun z => χ z * χ z := by ext z; ring
    rw [this]; exact hχ1.mul hχ1
  have hw2_diff : DifferentiableAt ℝ (fun z => ‖w z‖ ^ 2) y := by
    have heq : (fun z => ‖w z‖ ^ 2) =
        fun z => (w z 0 * w z 0 + w z 1 * w z 1) + w z 2 * w z 2 := by
      ext z; rw [norm_sq_eq_sum_three]; ring
    rw [heq]
    exact (((diff_coord hw1 0).mul (diff_coord hw1 0)).add
      ((diff_coord hw1 1).mul (diff_coord hw1 1))).add
      ((diff_coord hw1 2).mul (diff_coord hw1 2))
  have hZw_diff : DifferentiableAt ℝ (fun z => inner ℝ (Z z) (w z)) y := by
    have heq : (fun z => inner ℝ (Z z) (w z)) =
        fun z => (Z z 0 * w z 0 + Z z 1 * w z 1) + Z z 2 * w z 2 := by
      ext z; rw [inner_eq_sum_three]
    rw [heq]
    exact (((diff_coord hZ 0).mul (diff_coord hw1 0)).add
      ((diff_coord hZ 1).mul (diff_coord hw1 1))).add
      ((diff_coord hZ 2).mul (diff_coord hw1 2))
  have hφconv_diff : DifferentiableAt ℝ φ_conv y :=
    hχ2_diff.mul (((differentiableAt_const (1 / 2 : ℝ)).mul hw2_diff).add hZw_diff)
  have hdiv_conv : divV (fun z => φ_conv z • U z) y =
      χ y * inner ℝ (U y) (grad χ y) * (‖w y‖ ^ 2 + 2 * inner ℝ (Z y) (w y)) +
        χ y ^ 2 * inner ℝ (fderiv ℝ U y (U y)) (w y) +
        χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ w y (U y)) := by
    rw [divV_smul hφconv_diff hU, hdivU, mul_zero, add_zero]
    rw [inner_eq_sum_three (U y) (grad φ_conv y), inner_eq_sum_three (U y) (grad χ y)]
    simp only [grad_apply]
    have hdx_φ : ∀ i : Fin 3, dx φ_conv i y =
        2 * χ y * dx χ i y * ((1 / 2 : ℝ) * ‖w y‖ ^ 2 + inner ℝ (Z y) (w y)) +
          χ y ^ 2 * (inner ℝ (dx w i y) (w y) + inner ℝ (dx Z i y) (w y) +
            inner ℝ (Z y) (dx w i y)) := by
      intro i
      dsimp [φ_conv]
      have hdx_χ2 : dx (fun z => χ z ^ 2) i y = 2 * χ y * dx χ i y := by
        have : (fun z => χ z ^ 2) = fun z => χ z * χ z := by ext z; ring
        rw [this, dx_mul hχ1 hχ1]; ring
      have hhalf_w2 : DifferentiableAt ℝ (fun z => (1 / 2 : ℝ) * ‖w z‖ ^ 2) y :=
        (differentiableAt_const (1 / 2 : ℝ)).mul hw2_diff
      have hsum_wZ : DifferentiableAt ℝ (fun z => (1 / 2 : ℝ) * ‖w z‖ ^ 2 + inner ℝ (Z z) (w z)) y :=
        hhalf_w2.add hZw_diff
      rw [dx_mul hχ2_diff hsum_wZ,
        dx_add hhalf_w2 hZw_diff,
        dx_mul (differentiableAt_const (1 / 2 : ℝ)) hw2_diff,
        dx_const, zero_mul, zero_add, hdx_χ2, dx_norm_sq hw1, dx_inner hZ hw1]
      ring
    rw [hdx_φ 0, hdx_φ 1, hdx_φ 2, hU_fderiv_split]
    rw [fderiv_apply_eq_sum_dx w y (U y), fderiv_apply_eq_sum_dx Z y (U y),
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial]
    ring
  -- Pressure flux term:
  let φ_press : Space → ℝ := fun z => p z * χ z ^ 2
  have hφpress_diff : DifferentiableAt ℝ φ_press y := hp.mul hχ2_diff
  have hdiv_press : divV (fun z => φ_press z • w z) y =
      χ y ^ 2 * inner ℝ (grad p y) (w y) +
        2 * χ y * p y * inner ℝ (grad χ y) (w y) := by
    rw [divV_smul hφpress_diff hw1, hdivw, mul_zero, add_zero]
    rw [inner_eq_sum_three (w y) (grad φ_press y),
      inner_eq_sum_three (grad p y) (w y), inner_eq_sum_three (grad χ y) (w y)]
    simp only [grad_apply]
    have hdx_p : ∀ i : Fin 3, dx φ_press i y =
        dx p i y * χ y ^ 2 + p y * (2 * χ y * dx χ i y) := by
      intro i
      dsimp [φ_press]
      have hdx_χ2 : dx (fun z => χ z ^ 2) i y = 2 * χ y * dx χ i y := by
        have : (fun z => χ z ^ 2) = fun z => χ z * χ z := by ext z; ring
        rw [this, dx_mul hχ1 hχ1]; ring
      rw [dx_mul hp hχ2_diff, hdx_χ2]
    rw [hdx_p 0, hdx_p 1, hdx_p 2]
    ring
  -- Combine all three divergences and use the PDE:
  have hdiv_total : divV (energyFluxField χ U w Z p) y =
      divV X_lap y - divV (fun z => φ_conv z • U z) y - divV (fun z => φ_press z • w z) y := by
    have hXc : DifferentiableAt ℝ (fun z => φ_conv z • U z) y := hφconv_diff.smul hU
    have hXp : DifferentiableAt ℝ (fun z => φ_press z • w z) y := hφpress_diff.smul hw1
    have hX12 : DifferentiableAt ℝ (fun z => X_lap z - φ_conv z • U z) y := hXlap_diff.sub hXc
    change divV (fun z => (X_lap z - φ_conv z • U z) - φ_press z • w z) y = _
    rw [divV_sub hX12 hXp, divV_sub hXlap_diff hXc]
  have hpde_inner : inner ℝ dt_w (w y) =
      inner ℝ (w y) (lap w y) - inner ℝ (fderiv ℝ U y (U y)) (w y) -
        inner ℝ (grad p y) (w y) := by
    have hdt : dt_w = lap w y - fderiv ℝ U y (U y) - grad p y := by
      calc
        dt_w = (dt_w - lap w y) + lap w y := by abel
        _ = (- fderiv ℝ U y (U y) - grad p y) + lap w y := by rw [hpde]
        _ = lap w y - fderiv ℝ U y (U y) - grad p y := by abel
    rw [hdt, inner_sub_left, inner_sub_left, real_inner_comm (lap w y) (w y)]
  rw [hdiv_total, hdiv_Xlap, hdiv_conv, hdiv_press, hpde_inner]
  ring

/-- Integrated spatial energy identity on `B_R` for `w = V - e` tested against `χ² w`,
after applying the 3D compactly supported divergence theorem to `energyFluxField`:
all boundary terms vanish and `∫ χ² ⟪∂_s w, w⟫ + ∫ χ² |∇w|²` decomposes into the Laplacian
cutoff, pressure cutoff, convective cutoff, and main convection integrals. -/
theorem localRemainder_spatial_energy_identity
    {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {ζ χ : Space → ℝ} {R A C_P C_harm C_heat C₁ C₂ : ℝ}
    (hR_pos : 0 < R)
    (hζ : IsSliceCutoff ζ)
    (hχ : IsEnergyCutoff χ R C₁ C₂)
    (H_heat : HeatSemigroupTextbook C_heat)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 0) :
    let w := localRemainder U b ζ R
    let e := heatEvolution (solenoidalExtension (U (-1)) ζ R)
    let Z : Space → Space := fun y => e s y - b s y
    IntegrableOn (fun y => 2 * (χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)))
      (ball (0 : Space) R) volume ∧
    IntegrableOn (fun y => χ y ^ 2 * gradSq (w s) y) (ball (0 : Space) R) volume ∧
    IntegrableOn (fun y => ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y))
      (ball (0 : Space) R) volume ∧
    IntegrableOn (fun y => 2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y))
      (ball (0 : Space) R) volume ∧
    IntegrableOn
      (fun y => χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y)))
      (ball (0 : Space) R) volume ∧
    IntegrableOn (fun y => χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y)))
      (ball (0 : Space) R) volume ∧
    (∫ y in ball (0 : Space) R, χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)) +
      (∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y) =
    (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y)) +
    (∫ y in ball (0 : Space) R, 2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y)) +
    (∫ y in ball (0 : Space) R,
      χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y))) +
    (∫ y in ball (0 : Space) R, χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y))) := by
  intro w e Z
  have hs_cc : s ∈ Icc (-1 : ℝ) 0 := Ioo_subset_Icc_self hs
  have hsub2R : ball (0 : Space) R ⊆ ball (0 : Space) (2 * R) :=
    ball_subset_ball (by linarith)
  have hf_smooth : ContDiffOn ℝ ∞ (U (-1)) (ball (0 : Space) (2 * R)) :=
    slice_contDiffOn H.U_smooth (by simp)
  have hfext_cd := contDiff_solenoidalExtension hR_pos hζ hf_smooth
  have hfext_cs := hasCompactSupport_solenoidalExtension (f := U (-1)) hR_pos hζ
  have he_smooth : smooth e univ (Icc (-1) 0) :=
    H_heat.evolution_smooth (solenoidalExtension (U (-1)) ζ R) hfext_cd hfext_cs
  have hw_smooth := localRemainder_smooth hR_pos hζ H_heat H
  -- Spatial smoothness on `B_R` at slice `s`:
  have hU_cd : ContDiffOn ℝ ∞ (U s) (ball (0 : Space) R) :=
    (slice_contDiffOn H.U_smooth hs_cc).mono hsub2R
  have hb_cd : ContDiffOn ℝ ∞ (b s) (ball (0 : Space) R) :=
    slice_contDiffOn H.b_smooth hs_cc
  have he_cd : ContDiffOn ℝ ∞ (e s) (ball (0 : Space) R) :=
    (slice_contDiffOn he_smooth hs_cc).mono (subset_univ _)
  have hw_cd : ContDiffOn ℝ ∞ (w s) (ball (0 : Space) R) :=
    slice_contDiffOn hw_smooth hs_cc
  have hP_cd : ContDiffOn ℝ ∞ (P₀ s) (ball (0 : Space) R) :=
    slice_contDiffOn H.P₀_smooth hs_cc
  have hZ_cd : ContDiffOn ℝ ∞ Z (ball (0 : Space) R) := he_cd.sub hb_cd
  -- Compact closed support `K := tsupport χ ⊆ B_R`:
  let K : Set Space := tsupport χ
  have hK_closed : IsClosed K := isClosed_tsupport χ
  have hK_sub : K ⊆ ball (0 : Space) R := hχ.tsupport_subset
  have hχ_zero_off : ∀ y ∉ K, χ y = 0 := fun _ hy => image_eq_zero_of_notMem_tsupport hy
  have hgradχ_zero_off : ∀ y ∉ K, grad χ y = 0 := by
    intro y hy
    rw [notMem_tsupport_iff_eventuallyEq] at hy
    ext i
    simp [grad_apply, dx, hy.fderiv_eq]
  have hlapχ_zero_off : ∀ y ∉ K, lap χ y = 0 := by
    intro y hy
    rw [notMem_tsupport_iff_eventuallyEq] at hy
    unfold lap
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1' : dx χ i =ᶠ[𝓝 y] 0 := by
      obtain ⟨W, hW0, hW_open, hyW⟩ := _root_.eventually_nhds_iff.mp hy
      refine _root_.eventually_nhds_iff.mpr ⟨W, ?_, hW_open, hyW⟩
      intro z hz
      have hev : χ =ᶠ[𝓝 z] 0 := _root_.eventually_nhds_iff.mpr ⟨W, hW0, hW_open, hz⟩
      simp [dx, hev.fderiv_eq]
    simp [dx, h1'.fderiv_eq]
  -- Continuity of spatial derivatives of `w s`, `U s`, `P₀ s` on `B_R`:
  have hdxw_cd : ∀ i : Fin 3, ContDiffOn ℝ ∞ (dx (w s) i) (ball (0 : Space) R) := by
    intro i
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (w s)) (ball (0 : Space) R) := by
      have h1 := hw_cd.fderivWithin isOpen_ball.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)
      refine h1.congr fun y hy => ?_
      exact (fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hy)).symm
    exact (ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.comp_contDiffOn hfd
  have hgradSq_cont : ContinuousOn (gradSq (w s)) (ball (0 : Space) R) := by
    have heq : gradSq (w s) =
        fun y => ‖dx (w s) 0 y‖ ^ 2 + ‖dx (w s) 1 y‖ ^ 2 + ‖dx (w s) 2 y‖ ^ 2 := by
      ext y; simp [gradSq, Fin.sum_univ_three]
    rw [heq]
    exact ((((hdxw_cd 0).continuousOn.norm.pow 2).add
      ((hdxw_cd 1).continuousOn.norm.pow 2)).add
      ((hdxw_cd 2).continuousOn.norm.pow 2))
  have hdxU_cd : ∀ i : Fin 3, ContDiffOn ℝ ∞ (dx (U s) i) (ball (0 : Space) R) := by
    intro i
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (U s)) (ball (0 : Space) R) := by
      have h1 := hU_cd.fderivWithin isOpen_ball.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)
      refine h1.congr fun y hy => ?_
      exact (fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hy)).symm
    exact (ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.comp_contDiffOn hfd
  have hfderivU_cont : ContinuousOn (fun y => fderiv ℝ (U s) y (U s y)) (ball (0 : Space) R) := by
    have heq : (fun y => fderiv ℝ (U s) y (U s y)) =
        fun y => (U s y 0) • dx (U s) 0 y + (U s y 1) • dx (U s) 1 y + (U s y 2) • dx (U s) 2 y := by
      ext y k; rw [fderiv_apply_eq_sum_dx, Fin.sum_univ_three]
    rw [heq]
    exact (((((coordCLM 0).continuous.comp_continuousOn hU_cd.continuousOn).smul
      (hdxU_cd 0).continuousOn).add
      (((coordCLM 1).continuous.comp_continuousOn hU_cd.continuousOn).smul
      (hdxU_cd 1).continuousOn)).add
      (((coordCLM 2).continuous.comp_continuousOn hU_cd.continuousOn).smul
      (hdxU_cd 2).continuousOn))
  have hfderivwU_cont : ContinuousOn (fun y => fderiv ℝ (w s) y (U s y)) (ball (0 : Space) R) := by
    have heq : (fun y => fderiv ℝ (w s) y (U s y)) =
        fun y => (U s y 0) • dx (w s) 0 y + (U s y 1) • dx (w s) 1 y + (U s y 2) • dx (w s) 2 y := by
      ext y k; rw [fderiv_apply_eq_sum_dx, Fin.sum_univ_three]
    rw [heq]
    exact (((((coordCLM 0).continuous.comp_continuousOn hU_cd.continuousOn).smul
      (hdxw_cd 0).continuousOn).add
      (((coordCLM 1).continuous.comp_continuousOn hU_cd.continuousOn).smul
      (hdxw_cd 1).continuousOn)).add
      (((coordCLM 2).continuous.comp_continuousOn hU_cd.continuousOn).smul
      (hdxw_cd 2).continuousOn))
  have hgradP_cont : ContinuousOn (grad (P₀ s)) (ball (0 : Space) R) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (P₀ s)) (ball (0 : Space) R) := by
      have h1 := hP_cd.fderivWithin isOpen_ball.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)
      refine h1.congr fun y hy => ?_
      exact (fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hy)).symm
    have heq : grad (P₀ s) = fun y =>
        (dx (P₀ s) 0 y) • direction 0 + (dx (P₀ s) 1 y) • direction 1 +
          (dx (P₀ s) 2 y) • direction 2 := by
      ext y j; rw [space_eq_sum_direction (grad (P₀ s) y), Fin.sum_univ_three]; rfl
    rw [heq]
    have h_i : ∀ i : Fin 3, ContinuousOn (dx (P₀ s) i) (ball (0 : Space) R) := fun i =>
      (ContinuousLinearMap.apply ℝ ℝ (direction i)).continuous.comp_continuousOn hfd.continuousOn
    exact (((h_i 0).smul continuousOn_const).add ((h_i 1).smul continuousOn_const)).add
      ((h_i 2).smul continuousOn_const)
  have hlapw_cont : ContinuousOn (lap (w s)) (ball (0 : Space) R) := by
    have h_i : ∀ i : Fin 3, ContinuousOn (dx (dx (w s) i) i) (ball (0 : Space) R) := by
      intro i
      have hfd := (hdxw_cd i).fderivWithin isOpen_ball.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)
      have hfd' : ContDiffOn ℝ ∞ (fderiv ℝ (dx (w s) i)) (ball (0 : Space) R) :=
        hfd.congr fun y hy => (fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hy)).symm
      exact (ContinuousLinearMap.apply ℝ Space (direction i)).continuous.comp_continuousOn
        hfd'.continuousOn
    have heq : lap (w s) = fun y =>
        dx (dx (w s) 0) 0 y + dx (dx (w s) 1) 1 y + dx (dx (w s) 2) 2 y := by
      ext y k; simp [lap, Fin.sum_univ_three]
    rw [heq]
    exact ((h_i 0).add (h_i 1)).add (h_i 2)
  have hdtw_cont : ContinuousOn (fun y => deriv (fun σ => w σ y) s) (ball (0 : Space) R) := by
    refine ((hlapw_cont.sub hfderivU_cont).sub hgradP_cont).congr fun y hy => ?_
    have hpde := localRemainder_pde hR_pos hζ H_heat H s hs y hy
    calc
      deriv (fun σ => w σ y) s = (deriv (fun σ => w σ y) s - lap (w s) y) + lap (w s) y := by abel
      _ = (- fderiv ℝ (U s) y (U s y) - grad (P₀ s) y) + lap (w s) y := by rw [hpde]
      _ = lap (w s) y - fderiv ℝ (U s) y (U s y) - grad (P₀ s) y := by abel
  -- Continuity of `grad χ` and `lap χ`:
  have hdxχ_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (dx χ i) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.comp (hχ.smooth.fderiv_right (by norm_num))
  have hgradχ_cont : Continuous (grad χ) := by
    have heq : grad χ = fun y =>
        (dx χ 0 y) • direction 0 + (dx χ 1 y) • direction 1 + (dx χ 2 y) • direction 2 := by
      ext y j; rw [space_eq_sum_direction (grad χ y), Fin.sum_univ_three]; rfl
    rw [heq]
    exact ((((hdxχ_cd 0).continuous.smul continuous_const).add
      ((hdxχ_cd 1).continuous.smul continuous_const)).add
      ((hdxχ_cd 2).continuous.smul continuous_const))
  have hlapχ_cont : Continuous (lap χ) := by
    have h_i : ∀ i : Fin 3, Continuous (dx (dx χ i) i) := fun i =>
      ((ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.comp
        ((hdxχ_cd i).fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
    have heq : lap χ = fun y => dx (dx χ 0) 0 y + dx (dx χ 1) 1 y + dx (dx χ 2) 2 y := by
      ext y; simp [lap, Fin.sum_univ_three]
    rw [heq]
    exact ((h_i 0).add (h_i 1)).add (h_i 2)
  -- Integrability of every term in the instantaneous energy identity via compact support `K ⊆ B_R`:
  have hint_dt : IntegrableOn (fun y => χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y))
      (ball (0 : Space) R) volume := by
    refine (integrable_of_continuousOn_ball_of_zero_off hK_closed hK_sub ?_ ?_).integrableOn
    · exact (hχ.smooth.continuous.pow 2).continuousOn.mul (hdtw_cont.inner hw_cd.continuousOn)
    · intro y hy; simp [hχ_zero_off y hy]
  have hint_dt2 : IntegrableOn (fun y => 2 * (χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)))
      (ball (0 : Space) R) volume := hint_dt.const_mul 2
  have hint_grad : IntegrableOn (fun y => χ y ^ 2 * gradSq (w s) y)
      (ball (0 : Space) R) volume := by
    refine (integrable_of_continuousOn_ball_of_zero_off hK_closed hK_sub ?_ ?_).integrableOn
    · exact (hχ.smooth.continuous.pow 2).continuousOn.mul hgradSq_cont
    · intro y hy; simp [hχ_zero_off y hy]
  have hint_Rlap : IntegrableOn (fun y => ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y))
      (ball (0 : Space) R) volume := by
    refine (integrable_of_continuousOn_ball_of_zero_off hK_closed hK_sub ?_ ?_).integrableOn
    · exact (hw_cd.continuousOn.norm.pow 2).mul
        (((hgradχ_cont.norm.pow 2).add (hχ.smooth.continuous.mul hlapχ_cont)).continuousOn)
    · intro y hy; simp [hχ_zero_off y hy, hgradχ_zero_off y hy, hlapχ_zero_off y hy]
  have hint_Rpress : IntegrableOn (fun y => 2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y))
      (ball (0 : Space) R) volume := by
    refine (integrable_of_continuousOn_ball_of_zero_off hK_closed hK_sub ?_ ?_).integrableOn
    · exact (((continuousOn_const.mul hχ.smooth.continuous.continuousOn).mul hP_cd.continuousOn).mul
        (hgradχ_cont.continuousOn.inner hw_cd.continuousOn))
    · intro y hy; simp [hχ_zero_off y hy]
  have hint_Rconv_cut : IntegrableOn
      (fun y => χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y)))
      (ball (0 : Space) R) volume := by
    refine (integrable_of_continuousOn_ball_of_zero_off hK_closed hK_sub ?_ ?_).integrableOn
    · exact ((hχ.smooth.continuous.continuousOn.mul
        (hU_cd.continuousOn.inner hgradχ_cont.continuousOn)).mul
        ((hw_cd.continuousOn.norm.pow 2).add
          (continuousOn_const.mul (hZ_cd.continuousOn.inner hw_cd.continuousOn))))
    · intro y hy; simp [hχ_zero_off y hy]
  have hint_Rconv_main : IntegrableOn
      (fun y => χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y)))
      (ball (0 : Space) R) volume := by
    refine (integrable_of_continuousOn_ball_of_zero_off hK_closed hK_sub ?_ ?_).integrableOn
    · exact (hχ.smooth.continuous.pow 2).continuousOn.mul
        (hZ_cd.continuousOn.inner hfderivwU_cont)
    · intro y hy; simp [hχ_zero_off y hy]
  -- Divergence of the flux field vanishes when integrated over `B_R`:
  let X_flux := energyFluxField χ (U s) (w s) Z (P₀ s)
  have hXflux_cd : ContDiffOn ℝ 1 X_flux (ball (0 : Space) R) := by
    have hχ_cd1 : ContDiffOn ℝ 1 χ (ball (0 : Space) R) := hχ.smooth.contDiffOn.of_le (by simp)
    have hdxχ_cd1 : ∀ i : Fin 3, ContDiffOn ℝ 1 (dx χ i) (ball (0 : Space) R) :=
      fun i => (hdxχ_cd i).contDiffOn.of_le (by simp)
    have hw_cd1 : ContDiffOn ℝ 1 (w s) (ball (0 : Space) R) := hw_cd.of_le (by simp)
    have hdxw_cd1 : ∀ i : Fin 3, ContDiffOn ℝ 1 (dx (w s) i) (ball (0 : Space) R) :=
      fun i => (hdxw_cd i).of_le (by simp)
    have hU_cd1 : ContDiffOn ℝ 1 (U s) (ball (0 : Space) R) := hU_cd.of_le (by simp)
    have hZ_cd1 : ContDiffOn ℝ 1 Z (ball (0 : Space) R) := hZ_cd.of_le (by simp)
    have hP_cd1 : ContDiffOn ℝ 1 (P₀ s) (ball (0 : Space) R) := hP_cd.of_le (by simp)
    have h_inner_cd : ∀ (A B : Space → Space),
        ContDiffOn ℝ 1 A (ball (0 : Space) R) → ContDiffOn ℝ 1 B (ball (0 : Space) R) →
        ContDiffOn ℝ 1 (fun y => inner ℝ (A y) (B y)) (ball (0 : Space) R) := by
      intro A B hA1 hB1
      have heq : (fun y => inner ℝ (A y) (B y)) =
          fun y => (coordCLM 0 (A y) * coordCLM 0 (B y) +
            coordCLM 1 (A y) * coordCLM 1 (B y)) +
            coordCLM 2 (A y) * coordCLM 2 (B y) := by
        ext y; rw [inner_eq_sum_three]; rfl
      rw [heq]
      have h0A : ContDiffOn ℝ 1 (fun y => coordCLM 0 (A y)) (ball (0 : Space) R) :=
        (coordCLM 0).contDiff.comp_contDiffOn hA1
      have h0B : ContDiffOn ℝ 1 (fun y => coordCLM 0 (B y)) (ball (0 : Space) R) :=
        (coordCLM 0).contDiff.comp_contDiffOn hB1
      have h1A : ContDiffOn ℝ 1 (fun y => coordCLM 1 (A y)) (ball (0 : Space) R) :=
        (coordCLM 1).contDiff.comp_contDiffOn hA1
      have h1B : ContDiffOn ℝ 1 (fun y => coordCLM 1 (B y)) (ball (0 : Space) R) :=
        (coordCLM 1).contDiff.comp_contDiffOn hB1
      have h2A : ContDiffOn ℝ 1 (fun y => coordCLM 2 (A y)) (ball (0 : Space) R) :=
        (coordCLM 2).contDiff.comp_contDiffOn hA1
      have h2B : ContDiffOn ℝ 1 (fun y => coordCLM 2 (B y)) (ball (0 : Space) R) :=
        (coordCLM 2).contDiff.comp_contDiffOn hB1
      exact ((h0A.mul h0B).add (h1A.mul h1B)).add (h2A.mul h2B)
    have hw2_cd1 : ContDiffOn ℝ 1 (fun y => ‖w s y‖ ^ 2) (ball (0 : Space) R) := by
      have heq : (fun y => ‖w s y‖ ^ 2) = fun y => inner ℝ (w s y) (w s y) := by
        ext y; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact h_inner_cd _ _ hw_cd1 hw_cd1
    have hχ2_cd1 : ContDiffOn ℝ 1 (fun y => χ y ^ 2) (ball (0 : Space) R) := by
      have heq : (fun y => χ y ^ 2) = fun y => χ y * χ y := by ext y; ring
      rw [heq]; exact hχ_cd1.mul hχ_cd1
    have hclap_cd1 : ∀ i : Fin 3, ContDiffOn ℝ 1
        (fun y => (χ y ^ 2 * inner ℝ (w s y) (dx (w s) i y) - ‖w s y‖ ^ 2 * χ y * dx χ i y) •
          direction i) (ball (0 : Space) R) := fun i =>
      ((hχ2_cd1.mul (h_inner_cd _ _ hw_cd1 (hdxw_cd1 i))).sub
        ((hw2_cd1.mul hχ_cd1).mul (hdxχ_cd1 i))).smul contDiffOn_const
    have hX1 : ContDiffOn ℝ 1
        (fun y => ∑ i : Fin 3,
          (χ y ^ 2 * inner ℝ (w s y) (dx (w s) i y) - ‖w s y‖ ^ 2 * χ y * dx χ i y) • direction i)
        (ball (0 : Space) R) := by
      have heq : (fun y => ∑ i : Fin 3,
          (χ y ^ 2 * inner ℝ (w s y) (dx (w s) i y) - ‖w s y‖ ^ 2 * χ y * dx χ i y) • direction i) =
          fun y =>
            (χ y ^ 2 * inner ℝ (w s y) (dx (w s) 0 y) - ‖w s y‖ ^ 2 * χ y * dx χ 0 y) • direction 0 +
            (χ y ^ 2 * inner ℝ (w s y) (dx (w s) 1 y) - ‖w s y‖ ^ 2 * χ y * dx χ 1 y) • direction 1 +
            (χ y ^ 2 * inner ℝ (w s y) (dx (w s) 2 y) - ‖w s y‖ ^ 2 * χ y * dx χ 2 y) • direction 2 := by
        ext y k; simp [Fin.sum_univ_three]
      rw [heq]
      exact ((hclap_cd1 0).add (hclap_cd1 1)).add (hclap_cd1 2)
    have hX2 : ContDiffOn ℝ 1
        (fun y => (χ y ^ 2 * ((1 / 2 : ℝ) * ‖w s y‖ ^ 2 + inner ℝ (Z y) (w s y))) • U s y)
        (ball (0 : Space) R) :=
      (hχ2_cd1.mul (((contDiffOn_const (c := (1 / 2 : ℝ))).mul hw2_cd1).add
        (h_inner_cd _ _ hZ_cd1 hw_cd1))).smul hU_cd1
    have hX3 : ContDiffOn ℝ 1 (fun y => (P₀ s y * χ y ^ 2) • w s y) (ball (0 : Space) R) :=
      (hP_cd1.mul hχ2_cd1).smul hw_cd1
    exact (hX1.sub hX2).sub hX3
  have hXflux_supp : tsupport X_flux ⊆ ball (0 : Space) R := by
    refine (closure_minimal ?_ hK_closed).trans hK_sub
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnotK
    apply hy
    unfold X_flux energyFluxField
    simp [hχ_zero_off y hnotK]
  have hdiv_int_zero : ∫ y in ball (0 : Space) R, divV X_flux y = 0 :=
    setIntegral_ball_divV_eq_zero hR_pos hXflux_cd hXflux_supp
  have hint_divX : IntegrableOn (divV X_flux) (ball (0 : Space) R) volume := by
    have hglob : ContDiff ℝ 1 X_flux :=
      contDiff_of_contDiffOn_ball_of_tsupport_subset hXflux_cd hXflux_supp
    have hfd : Continuous (fderiv ℝ X_flux) := hglob.continuous_fderiv (by decide)
    have h_each : ∀ i : Fin 3, Continuous (fun y => dx X_flux i y i) := fun i =>
      ((coordCLM i).comp (ContinuousLinearMap.apply ℝ Space (direction i))).continuous.comp hfd
    have hcont : Continuous (divV X_flux) := by
      have heq : divV X_flux = fun y => dx X_flux 0 y 0 + dx X_flux 1 y 1 + dx X_flux 2 y 2 := by
        ext y; simp [divV, Fin.sum_univ_three]
      rw [heq]; exact ((h_each 0).add (h_each 1)).add (h_each 2)
    refine (integrable_of_continuousOn_ball_of_zero_off (isClosed_tsupport X_flux) hXflux_supp
      hcont.continuousOn ?_).integrableOn
    intro y hy
    rw [notMem_tsupport_iff_eventuallyEq] at hy
    unfold divV
    exact Finset.sum_eq_zero fun i _ => by simp [dx, hy.fderiv_eq]
  -- Integrated spatial energy identity on `B_R`:
  have hspatial_id :
      (∫ y in ball (0 : Space) R, χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)) +
        (∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y) =
      (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y)) +
      (∫ y in ball (0 : Space) R, 2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y)) +
      (∫ y in ball (0 : Space) R,
        χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y))) +
      (∫ y in ball (0 : Space) R, χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y))) := by
    rw [← integral_add hint_dt hint_grad]
    have hcongr :
        (∫ y in ball (0 : Space) R,
          χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y) + χ y ^ 2 * gradSq (w s) y) =
        ∫ y in ball (0 : Space) R,
          (((divV X_flux y + ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y)) +
            2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y)) +
            χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y))) +
            χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y)) := by
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy => ?_
      have hU_split_fn : U s = fun z => w s z + Z z := by
        ext z k; dsimp [w, Z, e, localRemainder, correctedVelocity]; ring
      have hw_diff_y : DifferentiableAt ℝ (w s) y :=
        (hw_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
      have hZ_diff_y : DifferentiableAt ℝ Z y :=
        (hZ_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
      have hfderiv_split : fderiv ℝ (U s) y (U s y) =
          fderiv ℝ (w s) y (U s y) + fderiv ℝ Z y (U s y) := by
        have hsum_fderiv : fderiv ℝ (w s + Z) y = fderiv ℝ (w s) y + fderiv ℝ Z y :=
          (hw_diff_y.hasFDerivAt.add hZ_diff_y.hasFDerivAt).fderiv
        have hU_eq_add : U s = w s + Z := hU_split_fn
        rw [hU_eq_add, hsum_fderiv]
        rfl
      exact energyFluxField_divV_identity
        (hχ.smooth.contDiffAt.of_le (by simp))
        ((hU_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
        ((hw_cd.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp))
        hZ_diff_y
        ((hP_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
        (H.U_solenoidal s hs_cc y (hsub2R hy))
        (localRemainder_solenoidal hR_pos hζ H_heat H s hs_cc y hy)
        (congrFun hU_split_fn y)
        hfderiv_split
        (localRemainder_pde hR_pos hζ H_heat H s hs y hy)
    have hi12 : IntegrableOn
        (fun y => divV X_flux y + ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y))
        (ball (0 : Space) R) volume :=
      hint_divX.add hint_Rlap
    have hi123 : IntegrableOn
        (fun y => (divV X_flux y + ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y)) +
          2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y))
        (ball (0 : Space) R) volume :=
      hi12.add hint_Rpress
    have hi1234 : IntegrableOn
        (fun y => ((divV X_flux y + ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y)) +
          2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y)) +
          χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y)))
        (ball (0 : Space) R) volume :=
      hi123.add hint_Rconv_cut
    rw [hcongr,
      integral_add hi1234 hint_Rconv_main,
      integral_add hi123 hint_Rconv_cut,
      integral_add hi12 hint_Rpress,
      integral_add hint_divX hint_Rlap, hdiv_int_zero, zero_add]
  exact ⟨hint_dt2, hint_grad, hint_Rlap, hint_Rpress, hint_Rconv_cut, hint_Rconv_main, hspatial_id⟩

/-- Instantaneous differential inequality for the cutoff remainder energy on `B_R`:
for every `s ∈ (-1, 0)` and `2 ≤ A ≤ R`,
`∫_{B_R} 2 χ² ⟪∂_s w, w⟫ + ∫_{B_R} χ² |∇w|² ≤ C_cut (A² / R + A³ / R) + C_conv A⁴ (s + 1)^{-1/2}`. -/
theorem localRemainder_instantaneous_energy_rate
    {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {ζ χ : Space → ℝ} {R A C_P C_harm C_ζ C_heat C₁ C₂ : ℝ}
    (hA : 2 ≤ A) (hAR : A ≤ R) (hCP : 0 ≤ C_P) (hCharm : 0 ≤ C_harm)
    (hC_ζ : 0 < C_ζ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hζ : IsSliceCutoff ζ) (hgrad_ζ : ∀ z, ‖grad ζ z‖ ≤ C_ζ)
    (hχ : IsEnergyCutoff χ R C₁ C₂)
    (H_heat : HeatSemigroupTextbook C_heat)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm) :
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
    let C_main : ℝ := C_Z6 ^ (1 / 3 : ℝ)
    let w := localRemainder U b ζ R
    ∀ s ∈ Ioo (-1 : ℝ) 0,
      IntegrableOn (fun y => 2 * (χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)))
        (ball (0 : Space) R) volume ∧
      IntegrableOn (fun y => χ y ^ 2 * gradSq (w s) y) (ball (0 : Space) R) volume ∧
      (∫ y in ball (0 : Space) R, 2 * (χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y))) +
        (∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y) ≤
        C_lap * (A ^ 2 / R) + C_sub * (A ^ 3 / R) +
          C_main * A ^ 4 * (s + 1) ^ (-(1 : ℝ) / 2) := by
  intro C_ext3 C_b3 C_w3 C_Z6 C_lap C_sub C_main w s hs
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hA_pos : 0 < A := by linarith
  have hs_cc : s ∈ Icc (-1 : ℝ) 0 := Ioo_subset_Icc_self hs
  have hs1_pos : 0 < s + 1 := by linarith [hs.1]
  have hs1_le1 : s + 1 ≤ 1 := by linarith [hs.2]
  have hsub2R : ball (0 : Space) R ⊆ ball (0 : Space) (2 * R) :=
    ball_subset_ball (by linarith)
  have hf_smooth : ContDiffOn ℝ ∞ (U (-1)) (ball (0 : Space) (2 * R)) :=
    slice_contDiffOn H.U_smooth (by simp)
  let f_ext := solenoidalExtension (U (-1)) ζ R
  have hfext_cd := contDiff_solenoidalExtension hR_pos hζ hf_smooth
  have hfext_cs := hasCompactSupport_solenoidalExtension (f := U (-1)) hR_pos hζ
  let e := heatEvolution f_ext
  let Z : Space → Space := fun y => e s y - b s y
  have he_smooth := H_heat.evolution_smooth f_ext hfext_cd hfext_cs
  have hZ_cd : ContDiffOn ℝ ∞ Z (ball (0 : Space) R) :=
    ((slice_contDiffOn he_smooth hs_cc).mono (subset_univ _)).sub
      (slice_contDiffOn H.b_smooth hs_cc)
  have hsp := localRemainder_spatial_energy_identity hR_pos hζ hχ H_heat H hs
  have hint_dt2 : IntegrableOn
      (fun y => 2 * (χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)))
      (ball (0 : Space) R) volume := hsp.1
  have hint_grad : IntegrableOn (fun y => χ y ^ 2 * gradSq (w s) y)
      (ball (0 : Space) R) volume := hsp.2.1
  have hint_Rlap : IntegrableOn (fun y => ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y))
      (ball (0 : Space) R) volume := hsp.2.2.1
  have hint_Rpress : IntegrableOn (fun y => 2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y))
      (ball (0 : Space) R) volume := hsp.2.2.2.1
  have hint_Rconv_cut : IntegrableOn
      (fun y => χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y)))
      (ball (0 : Space) R) volume := hsp.2.2.2.2.1
  have hint_Rconv_main : IntegrableOn
      (fun y => χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y)))
      (ball (0 : Space) R) volume := hsp.2.2.2.2.2.1
  have hspatial_id :
      (∫ y in ball (0 : Space) R, χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)) +
        (∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y) =
      (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y)) +
      (∫ y in ball (0 : Space) R, 2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y)) +
      (∫ y in ball (0 : Space) R,
        χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y))) +
      (∫ y in ball (0 : Space) R, χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y))) :=
    hsp.2.2.2.2.2.2
  -- Gather slice `L³` and `L⁶` bounds on `B_R`:
  have hU_int3 : IntegrableOn (fun y => ‖U s y‖ ^ 3) (ball (0 : Space) R) volume :=
    (H.U_critical s hs_cc).1.mono_set hsub2R
  have hU_mass3 : ∫ y in ball (0 : Space) R, ‖U s y‖ ^ 3 ≤ A ^ 3 :=
    (setIntegral_mono_set (H.U_critical s hs_cc).1 (ae_of_all _ fun _ => by positivity)
      (ae_of_all _ fun _ hy => hsub2R hy)).trans (H.U_critical s hs_cc).2
  obtain ⟨hb_int3, hb_mass3⟩ := harmonic_cubeMass_le hA hAR hCharm H hs_cc
  obtain ⟨hw_int3, hw_mass3⟩ :=
    localRemainder_cubeMass_le hA hAR hCharm hC_ζ.le hζ hgrad_ζ H_heat H hs_cc
  have hb_mass3' : ∫ y in ball (0 : Space) R, ‖b s y‖ ^ 3 ≤ C_b3 * A ^ 3 := hb_mass3
  have hw_mass3' : ∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3 ≤ C_w3 * A ^ 3 := hw_mass3
  have hf_crit := H.U_critical (-1) (by simp)
  have hfext_mass3 : cubeMass f_ext univ ≤ C_ext3 * A ^ 3 :=
    cubeMass_solenoidalExtension_le hR_pos hA_pos.le hC_ζ.le hζ hgrad_ζ
      hf_smooth (H.U_solenoidal (-1) (by simp)) hf_crit.1 hf_crit.2
  obtain ⟨he_int3_univ, he_mass3_univ⟩ :=
    H_heat.l3_contraction f_ext hfext_cd hfext_cs (s + 1) hs1_pos.le
  have he_int3 : IntegrableOn (fun y => ‖e s y‖ ^ 3) (ball (0 : Space) R) volume :=
    he_int3_univ.integrableOn
  have he_mass3 : ∫ y in ball (0 : Space) R, ‖e s y‖ ^ 3 ≤ C_ext3 * A ^ 3 :=
    (setIntegral_mono_set he_int3_univ.integrableOn (ae_of_all _ fun _ => by positivity)
      (ae_of_all _ fun _ _ => mem_univ _)).trans (he_mass3_univ.trans hfext_mass3)
  -- Bound 1: Laplacian cutoff term `≤ (C₁² + C₂) ((2/3) C_w3 + 4π/9) A² / R`:
  have hbound_lap :
      ∫ y in ball (0 : Space) R, ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y) ≤
        (C₁ ^ 2 + C₂) * ((2 / 3 : ℝ) * C_w3 + 4 * Real.pi / 9) * (A ^ 2 / R) := by
    have hconst_ball : IntegrableOn (fun _ : Space => (1 / 3 : ℝ) * (A / R) ^ 2)
        (ball (0 : Space) R) volume :=
      integrableOn_const (by rw [EuclideanSpace.volume_ball_fin_three]; finiteness)
    have hrhs_int : IntegrableOn
        (fun y => ((C₁ ^ 2 + C₂) * R⁻¹ ^ 2) *
          ((2 / (3 * (A / R))) * ‖w s y‖ ^ 3 + (1 / 3 : ℝ) * (A / R) ^ 2))
        (ball (0 : Space) R) volume :=
      ((hw_int3.const_mul _).add hconst_ball).const_mul _
    have hle := setIntegral_mono_on hint_Rlap hrhs_int isOpen_ball.measurableSet fun y _ => by
      have hg : ‖grad χ y‖ ^ 2 ≤ C₁ ^ 2 * R⁻¹ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hχ.grad_bound y) 2
        linarith [show (C₁ * R⁻¹) ^ 2 = C₁ ^ 2 * R⁻¹ ^ 2 by ring]
      have hl : χ y * lap χ y ≤ C₂ * R⁻¹ ^ 2 := by
        calc
          χ y * lap χ y ≤ χ y * |lap χ y| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (hχ.nonneg y)
          _ ≤ 1 * (C₂ * R⁻¹ ^ 2) :=
            mul_le_mul (hχ.le_one y) (hχ.lap_bound y) (abs_nonneg _) zero_le_one
          _ = C₂ * R⁻¹ ^ 2 := one_mul _
      have hχ_cut : ‖grad χ y‖ ^ 2 + χ y * lap χ y ≤ (C₁ ^ 2 + C₂) * R⁻¹ ^ 2 := by linarith
      have hw_sq := sq_le_cube_div_add ‖w s y‖ (A / R) (norm_nonneg _) (by positivity)
      calc
        ‖w s y‖ ^ 2 * (‖grad χ y‖ ^ 2 + χ y * lap χ y)
          ≤ ‖w s y‖ ^ 2 * ((C₁ ^ 2 + C₂) * R⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left hχ_cut (sq_nonneg _)
        _ = ((C₁ ^ 2 + C₂) * R⁻¹ ^ 2) * ‖w s y‖ ^ 2 := by ring
        _ ≤ ((C₁ ^ 2 + C₂) * R⁻¹ ^ 2) *
              ((2 / (3 * (A / R))) * ‖w s y‖ ^ 3 + (1 / 3 : ℝ) * (A / R) ^ 2) :=
            mul_le_mul_of_nonneg_left hw_sq (by positivity)
    rw [integral_const_mul, integral_add (hw_int3.const_mul _) hconst_ball,
      integral_const_mul, setIntegral_const, smul_eq_mul, volume_real_ball R hR_pos] at hle
    refine hle.trans ?_
    have h1 : (2 / (3 * (A / R))) * (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3) ≤
        (2 / (3 * (A / R))) * (C_w3 * A ^ 3) :=
      mul_le_mul_of_nonneg_left hw_mass3 (by positivity)
    have h2 : ((C₁ ^ 2 + C₂) * R⁻¹ ^ 2) *
        ((2 / (3 * (A / R))) * (C_w3 * A ^ 3) +
          (4 * Real.pi / 3 * R ^ 3) * ((1 / 3 : ℝ) * (A / R) ^ 2)) =
        (C₁ ^ 2 + C₂) * ((2 / 3 : ℝ) * C_w3 + 4 * Real.pi / 9) * (A ^ 2 / R) := by
      field_simp; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Bound 2: Pressure `P₀` cutoff term `≤ 2 C₁ ((2/3) (C_P + 1)^{3/2} + (1/3) C_w3) A³ / R`:
  have hbound_press :
      ∫ y in ball (0 : Space) R, 2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y) ≤
        2 * C₁ * ((2 / 3 : ℝ) * (C_P + 1) ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * C_w3) * (A ^ 3 / R) := by
    obtain ⟨hP_int, hP_mass⟩ := H.P₀_bound s hs_cc
    have hP_mass' : ∫ y in ball (0 : Space) R, |P₀ s y| ^ (3 / 2 : ℝ) ≤
        (C_P + 1) ^ (3 / 2 : ℝ) * A ^ 3 := by
      refine hP_mass.trans ?_
      have hle1 : C_P * A ^ 2 ≤ (C_P + 1) * A ^ 2 := by nlinarith
      calc
        (C_P * A ^ 2) ^ (3 / 2 : ℝ) ≤ ((C_P + 1) * A ^ 2) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle1 (by positivity)
        _ = (C_P + 1) ^ (3 / 2 : ℝ) * (A ^ 2) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
        _ = (C_P + 1) ^ (3 / 2 : ℝ) * A ^ 3 := by
          congr 1
          rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le]
          norm_num
    have hrhs_int : IntegrableOn
        (fun y => (2 * C₁ * R⁻¹ * A ^ 3) *
          ((2 / 3 : ℝ) * (|P₀ s y| ^ (3 / 2 : ℝ) / A ^ 3) + (1 / 3 : ℝ) * (‖w s y‖ ^ 3 / A ^ 3)))
        (ball (0 : Space) R) volume :=
      (((hP_int.div_const (A ^ 3)).const_mul _).add
        ((hw_int3.div_const (A ^ 3)).const_mul _)).const_mul _
    have hle := setIntegral_mono_on hint_Rpress hrhs_int isOpen_ball.measurableSet fun y _ => by
      have hcs : |inner ℝ (grad χ y) (w s y)| ≤ (C₁ * R⁻¹) * ‖w s y‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hχ.grad_bound y) (norm_nonneg _))
      have h1 : 2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y) ≤
          (2 * C₁ * R⁻¹) * (|P₀ s y| * ‖w s y‖) := by
        calc
          2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y)
            ≤ |2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y)| := le_abs_self _
          _ = 2 * χ y * |P₀ s y| * |inner ℝ (grad χ y) (w s y)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
                abs_of_nonneg (hχ.nonneg y)]
          _ ≤ 2 * 1 * |P₀ s y| * ((C₁ * R⁻¹) * ‖w s y‖) := by
              have hχ1 : 2 * χ y * |P₀ s y| ≤ 2 * 1 * |P₀ s y| :=
                mul_le_mul_of_nonneg_right (by linarith [hχ.le_one y]) (abs_nonneg _)
              exact mul_le_mul hχ1 hcs (abs_nonneg _) (by positivity)
          _ = (2 * C₁ * R⁻¹) * (|P₀ s y| * ‖w s y‖) := by ring
      have hyoung := mul_le_rpow_three_halves_add_cube (|P₀ s y| / A ^ 2) (‖w s y‖ / A)
        (by positivity) (by positivity)
      have hrew_p : (|P₀ s y| / A ^ 2) ^ (3 / 2 : ℝ) = |P₀ s y| ^ (3 / 2 : ℝ) / A ^ 3 := by
        rw [Real.div_rpow (abs_nonneg _) (by positivity),
          ← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le]
        norm_num
      have hrew_w : (‖w s y‖ / A) ^ 3 = ‖w s y‖ ^ 3 / A ^ 3 := div_pow _ _ 3
      rw [hrew_p, hrew_w] at hyoung
      have h2 : |P₀ s y| * ‖w s y‖ ≤ A ^ 3 *
          ((2 / 3 : ℝ) * (|P₀ s y| ^ (3 / 2 : ℝ) / A ^ 3) +
            (1 / 3 : ℝ) * (‖w s y‖ ^ 3 / A ^ 3)) := by
        have hmulA := mul_le_mul_of_nonneg_left hyoung (show 0 ≤ A ^ 3 by positivity)
        have hlhs : A ^ 3 * ((|P₀ s y| / A ^ 2) * (‖w s y‖ / A)) = |P₀ s y| * ‖w s y‖ := by
          field_simp
        rwa [hlhs] at hmulA
      calc
        2 * χ y * P₀ s y * inner ℝ (grad χ y) (w s y)
          ≤ (2 * C₁ * R⁻¹) * (A ^ 3 *
              ((2 / 3 : ℝ) * (|P₀ s y| ^ (3 / 2 : ℝ) / A ^ 3) +
                (1 / 3 : ℝ) * (‖w s y‖ ^ 3 / A ^ 3))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (2 * C₁ * R⁻¹ * A ^ 3) *
              ((2 / 3 : ℝ) * (|P₀ s y| ^ (3 / 2 : ℝ) / A ^ 3) +
                (1 / 3 : ℝ) * (‖w s y‖ ^ 3 / A ^ 3)) := by ring
    rw [integral_const_mul,
      integral_add ((hP_int.div_const _).const_mul _) ((hw_int3.div_const _).const_mul _),
      integral_const_mul, integral_const_mul, integral_div, integral_div] at hle
    refine hle.trans ?_
    have hp_div : (∫ y in ball (0 : Space) R, |P₀ s y| ^ (3 / 2 : ℝ)) / A ^ 3 ≤
        (C_P + 1) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact hP_mass'
    have hw_div : (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3) / A ^ 3 ≤ C_w3 := by
      rw [div_le_iff₀ (by positivity)]
      exact hw_mass3
    have hsum : (2 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, |P₀ s y| ^ (3 / 2 : ℝ)) / A ^ 3) +
        (1 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3) / A ^ 3) ≤
        (2 / 3 : ℝ) * (C_P + 1) ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * C_w3 := by linarith
    calc
      (2 * C₁ * R⁻¹ * A ^ 3) *
          ((2 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, |P₀ s y| ^ (3 / 2 : ℝ)) / A ^ 3) +
            (1 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3) / A ^ 3))
        ≤ (2 * C₁ * R⁻¹ * A ^ 3) *
            ((2 / 3 : ℝ) * (C_P + 1) ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * C_w3) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * C₁ * ((2 / 3 : ℝ) * (C_P + 1) ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * C_w3) *
            (A ^ 3 / R) := by field_simp
  -- Bound 3: Convective cutoff terms `≤ C₁ (...) A³ / R`:
  have hbound_conv_cut :
      ∫ y in ball (0 : Space) R,
        χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y)) ≤
        C₁ * ((1 / 3 : ℝ) * (1 + 2 * C_w3) +
          (2 / 3 : ℝ) * (1 + C_w3 + C_ext3) +
          (2 / 3 : ℝ) * (1 + C_w3 + C_b3)) * (A ^ 3 / R) := by
    have hrhs_int : IntegrableOn
        (fun y => (C₁ * R⁻¹) *
          ((1 / 3 : ℝ) * (‖U s y‖ ^ 3 + 2 * ‖w s y‖ ^ 3) +
            (2 / 3 : ℝ) * (‖U s y‖ ^ 3 + ‖w s y‖ ^ 3 + ‖e s y‖ ^ 3) +
            (2 / 3 : ℝ) * (‖U s y‖ ^ 3 + ‖w s y‖ ^ 3 + ‖b s y‖ ^ 3)))
        (ball (0 : Space) R) volume :=
      ((((((hU_int3.add (hw_int3.const_mul 2)).const_mul _).add
        (((hU_int3.add hw_int3).add he_int3).const_mul _)).add
        (((hU_int3.add hw_int3).add hb_int3).const_mul _))).const_mul _)
    have hle := setIntegral_mono_on hint_Rconv_cut hrhs_int isOpen_ball.measurableSet fun y _ => by
      have h1 : |inner ℝ (U s y) (grad χ y)| ≤ ‖U s y‖ * (C₁ * R⁻¹) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hχ.grad_bound y) (norm_nonneg _))
      have h2 : |‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y)| ≤
          ‖w s y‖ ^ 2 + 2 * ‖e s y‖ * ‖w s y‖ + 2 * ‖b s y‖ * ‖w s y‖ := by
        have hZ_norm : ‖Z y‖ ≤ ‖e s y‖ + ‖b s y‖ := norm_sub_le _ _
        have hinZ : |inner ℝ (Z y) (w s y)| ≤ (‖e s y‖ + ‖b s y‖) * ‖w s y‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hZ_norm (norm_nonneg _))
        calc
          |‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y)|
            ≤ |‖w s y‖ ^ 2| + |2 * inner ℝ (Z y) (w s y)| := abs_add_le _ _
          _ = ‖w s y‖ ^ 2 + 2 * |inner ℝ (Z y) (w s y)| := by
              rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (by norm_num)]
          _ ≤ ‖w s y‖ ^ 2 + 2 * ((‖e s y‖ + ‖b s y‖) * ‖w s y‖) := by linarith
          _ = ‖w s y‖ ^ 2 + 2 * ‖e s y‖ * ‖w s y‖ + 2 * ‖b s y‖ * ‖w s y‖ := by ring
      have h3 : χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y)) ≤
          (C₁ * R⁻¹) * (‖U s y‖ * ‖w s y‖ * ‖w s y‖ +
            2 * (‖U s y‖ * ‖w s y‖ * ‖e s y‖) + 2 * (‖U s y‖ * ‖w s y‖ * ‖b s y‖)) := by
        calc
          χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y))
            ≤ |χ y * inner ℝ (U s y) (grad χ y) * (‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y))| :=
              le_abs_self _
          _ = χ y * |inner ℝ (U s y) (grad χ y)| * |‖w s y‖ ^ 2 + 2 * inner ℝ (Z y) (w s y)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hχ.nonneg y)]
          _ ≤ 1 * (‖U s y‖ * (C₁ * R⁻¹)) *
                (‖w s y‖ ^ 2 + 2 * ‖e s y‖ * ‖w s y‖ + 2 * ‖b s y‖ * ‖w s y‖) := by
              have ha := mul_le_mul (hχ.le_one y) h1 (abs_nonneg _) zero_le_one
              exact mul_le_mul ha h2 (abs_nonneg _) (by positivity)
          _ = (C₁ * R⁻¹) * (‖U s y‖ * ‖w s y‖ * ‖w s y‖ +
                2 * (‖U s y‖ * ‖w s y‖ * ‖e s y‖) + 2 * (‖U s y‖ * ‖w s y‖ * ‖b s y‖)) := by ring
      have hm1 := mul_three_le_cubes ‖U s y‖ ‖w s y‖ ‖w s y‖
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      have hm2 := mul_three_le_cubes ‖U s y‖ ‖w s y‖ ‖e s y‖
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      have hm3 := mul_three_le_cubes ‖U s y‖ ‖w s y‖ ‖b s y‖
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hi_Uw : IntegrableOn (fun y => ‖U s y‖ ^ 3 + ‖w s y‖ ^ 3) (ball (0 : Space) R) volume :=
      hU_int3.add hw_int3
    have hi_Uw2 : IntegrableOn (fun y => ‖U s y‖ ^ 3 + 2 * ‖w s y‖ ^ 3)
        (ball (0 : Space) R) volume :=
      hU_int3.add (hw_int3.const_mul 2)
    have hi_Uwe : IntegrableOn (fun y => ‖U s y‖ ^ 3 + ‖w s y‖ ^ 3 + ‖e s y‖ ^ 3)
        (ball (0 : Space) R) volume :=
      hi_Uw.add he_int3
    have hi_Uwb : IntegrableOn (fun y => ‖U s y‖ ^ 3 + ‖w s y‖ ^ 3 + ‖b s y‖ ^ 3)
        (ball (0 : Space) R) volume :=
      hi_Uw.add hb_int3
    have hi_t1 : IntegrableOn (fun y => (1 / 3 : ℝ) * (‖U s y‖ ^ 3 + 2 * ‖w s y‖ ^ 3))
        (ball (0 : Space) R) volume :=
      hi_Uw2.const_mul _
    have hi_t2 : IntegrableOn
        (fun y => (2 / 3 : ℝ) * (‖U s y‖ ^ 3 + ‖w s y‖ ^ 3 + ‖e s y‖ ^ 3))
        (ball (0 : Space) R) volume :=
      hi_Uwe.const_mul _
    have hi_t3 : IntegrableOn
        (fun y => (2 / 3 : ℝ) * (‖U s y‖ ^ 3 + ‖w s y‖ ^ 3 + ‖b s y‖ ^ 3))
        (ball (0 : Space) R) volume :=
      hi_Uwb.const_mul _
    have hi_t12 : IntegrableOn
        (fun y => (1 / 3 : ℝ) * (‖U s y‖ ^ 3 + 2 * ‖w s y‖ ^ 3) +
          (2 / 3 : ℝ) * (‖U s y‖ ^ 3 + ‖w s y‖ ^ 3 + ‖e s y‖ ^ 3))
        (ball (0 : Space) R) volume :=
      hi_t1.add hi_t2
    rw [integral_const_mul,
      integral_add hi_t12 hi_t3,
      integral_add hi_t1 hi_t2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add hU_int3 (hw_int3.const_mul 2), integral_const_mul,
      integral_add hi_Uw he_int3,
      integral_add hi_Uw hb_int3,
      integral_add hU_int3 hw_int3] at hle
    refine hle.trans ?_
    have hsum :
        (1 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, ‖U s y‖ ^ 3) +
          2 * (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3)) +
        (2 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, ‖U s y‖ ^ 3) +
          (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3) +
          (∫ y in ball (0 : Space) R, ‖e s y‖ ^ 3)) +
        (2 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, ‖U s y‖ ^ 3) +
          (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3) +
          (∫ y in ball (0 : Space) R, ‖b s y‖ ^ 3)) ≤
        ((1 / 3 : ℝ) * (1 + 2 * C_w3) +
          (2 / 3 : ℝ) * (1 + C_w3 + C_ext3) +
          (2 / 3 : ℝ) * (1 + C_w3 + C_b3)) * A ^ 3 := by
      have hrhs_eq :
          ((1 / 3 : ℝ) * (1 + 2 * C_w3) +
            (2 / 3 : ℝ) * (1 + C_w3 + C_ext3) +
            (2 / 3 : ℝ) * (1 + C_w3 + C_b3)) * A ^ 3 =
          (5 / 3 : ℝ) * A ^ 3 + 2 * (C_w3 * A ^ 3) +
            (2 / 3 : ℝ) * (C_ext3 * A ^ 3) + (2 / 3 : ℝ) * (C_b3 * A ^ 3) := by ring
      rw [hrhs_eq]
      linarith [hU_mass3, hw_mass3', he_mass3, hb_mass3']
    calc
      (C₁ * R⁻¹) *
          ((1 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, ‖U s y‖ ^ 3) +
            2 * (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3)) +
          (2 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, ‖U s y‖ ^ 3) +
            (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3) +
            (∫ y in ball (0 : Space) R, ‖e s y‖ ^ 3)) +
          (2 / 3 : ℝ) * ((∫ y in ball (0 : Space) R, ‖U s y‖ ^ 3) +
            (∫ y in ball (0 : Space) R, ‖w s y‖ ^ 3) +
            (∫ y in ball (0 : Space) R, ‖b s y‖ ^ 3)))
        ≤ (C₁ * R⁻¹) * (((1 / 3 : ℝ) * (1 + 2 * C_w3) +
            (2 / 3 : ℝ) * (1 + C_w3 + C_ext3) +
            (2 / 3 : ℝ) * (1 + C_w3 + C_b3)) * A ^ 3) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C₁ * ((1 / 3 : ℝ) * (1 + 2 * C_w3) +
            (2 / 3 : ℝ) * (1 + C_w3 + C_ext3) +
            (2 / 3 : ℝ) * (1 + C_w3 + C_b3)) * (A ^ 3 / R) := by field_simp
  -- Bound 4: Remaining convection term `≤ (1/2) ∫_{B_R} χ² |∇w|² + (1/2) C_Z6^{1/3} A⁴ (s+1)^{-1/2}`:
  have hbound_conv_main :
      ∫ y in ball (0 : Space) R, χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y)) ≤
        (1 / 2 : ℝ) * (∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y) +
          (1 / 2 : ℝ) * C_main * A ^ 4 * (s + 1) ^ (-(1 : ℝ) / 2) := by
    obtain ⟨he_int6_univ, he_l6_univ⟩ :=
      H_heat.l3_to_l6_smoothing f_ext hfext_cd hfext_cs (s + 1) hs1_pos
    have he_int6 : IntegrableOn (fun y => ‖e s y‖ ^ 6) (ball (0 : Space) R) volume :=
      he_int6_univ.integrableOn
    have he_l6 : ∫ y in ball (0 : Space) R, ‖e s y‖ ^ 6 ≤
        C_heat ^ 6 * C_ext3 ^ 2 * A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) := by
      have h1 : ∫ y in ball (0 : Space) R, ‖e s y‖ ^ 6 ≤ ∫ y : Space, ‖e s y‖ ^ 6 :=
        setIntegral_le_integral he_int6_univ (ae_of_all _ fun _ => by positivity)
      refine h1.trans (he_l6_univ.trans ?_)
      have hmass_sq : (cubeMass f_ext univ) ^ 2 ≤ (C_ext3 * A ^ 3) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun _ => by positivity) hfext_mass3 2
      have hC_pos := H_heat.C_heat_pos
      calc
        C_heat ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) * (cubeMass f_ext univ) ^ 2
          ≤ C_heat ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) * (C_ext3 * A ^ 3) ^ 2 :=
            mul_le_mul_of_nonneg_left hmass_sq (by positivity)
        _ = C_heat ^ 6 * C_ext3 ^ 2 * A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) := by ring
    obtain ⟨hb_int6, hb_l6⟩ := harmonic_l6_le hA hAR hCharm H hs_cc
    have hb_l6' : ∫ y in ball (0 : Space) R, ‖b s y‖ ^ 6 ≤
        (256 * Real.pi / 3 * C_harm ^ 6) * A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) := by
      refine hb_l6.trans ?_
      have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR1
      have hAR6 : A ^ 6 / R ^ 3 ≤ A ^ 6 := div_le_self (by positivity) hR3
      have hs_rpow : 1 ≤ (s + 1) ^ (-(3 : ℝ) / 2) := by
        rw [show (-(3 : ℝ) / 2) = - ((3 : ℝ) / 2) by ring, Real.rpow_neg hs1_pos.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hs1_pos _)).mpr
          (Real.rpow_le_one hs1_pos.le hs1_le1 (by norm_num))
      calc
        (256 * Real.pi / 3 * C_harm ^ 6) * (A ^ 6 / R ^ 3)
          ≤ (256 * Real.pi / 3 * C_harm ^ 6) * A ^ 6 :=
            mul_le_mul_of_nonneg_left hAR6 (by positivity)
        _ = ((256 * Real.pi / 3 * C_harm ^ 6) * A ^ 6) * 1 := (mul_one _).symm
        _ ≤ ((256 * Real.pi / 3 * C_harm ^ 6) * A ^ 6) * (s + 1) ^ (-(3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hs_rpow (by positivity)
        _ = (256 * Real.pi / 3 * C_harm ^ 6) * A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) := by ring
    have hZ_cont6 : ContinuousOn (fun y => ‖Z y‖ ^ 6) (ball (0 : Space) R) :=
      (hZ_cd.continuousOn.norm).pow 6
    have hZ_dom : IntegrableOn (fun y => 32 * (‖e s y‖ ^ 6 + ‖b s y‖ ^ 6))
        (ball (0 : Space) R) volume :=
      (he_int6.add hb_int6).const_mul 32
    have hZ_pt6 : ∀ y ∈ ball (0 : Space) R, ‖Z y‖ ^ 6 ≤ 32 * (‖e s y‖ ^ 6 + ‖b s y‖ ^ 6) :=
      fun y _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (e s y) (b s y)) 6).trans
        (add_pow_six_le _ _ (norm_nonneg _) (norm_nonneg _))
    have hZ_int6 : IntegrableOn (fun y => ‖Z y‖ ^ 6) (ball (0 : Space) R) volume := by
      refine hZ_dom.mono' (hZ_cont6.aestronglyMeasurable isOpen_ball.measurableSet) ?_
      refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact hZ_pt6 y hy
    have hCZ6_pos : 0 < C_Z6 := by
      dsimp [C_Z6]
      have := H_heat.C_heat_pos
      positivity
    have hZ_l6 : ∫ y in ball (0 : Space) R, ‖Z y‖ ^ 6 ≤
        C_Z6 * A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) := by
      have h1 := setIntegral_mono_on hZ_int6 hZ_dom isOpen_ball.measurableSet hZ_pt6
      rw [integral_const_mul, integral_add he_int6 hb_int6] at h1
      refine h1.trans ?_
      have hsum : 32 * ((∫ y in ball (0 : Space) R, ‖e s y‖ ^ 6) +
          (∫ y in ball (0 : Space) R, ‖b s y‖ ^ 6)) ≤
          32 * (C_heat ^ 6 * C_ext3 ^ 2 + 256 * Real.pi / 3 * C_harm ^ 6) *
            A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) := by
        calc
          32 * ((∫ y in ball (0 : Space) R, ‖e s y‖ ^ 6) +
              (∫ y in ball (0 : Space) R, ‖b s y‖ ^ 6))
            ≤ 32 * (C_heat ^ 6 * C_ext3 ^ 2 * A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) +
                (256 * Real.pi / 3 * C_harm ^ 6) * A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (add_le_add he_l6 hb_l6') (by norm_num)
          _ = 32 * (C_heat ^ 6 * C_ext3 ^ 2 + 256 * Real.pi / 3 * C_harm ^ 6) *
                A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) := by ring
      refine hsum.trans ?_
      have : 32 * (C_heat ^ 6 * C_ext3 ^ 2 + 256 * Real.pi / 3 * C_harm ^ 6) ≤ C_Z6 := by
        dsimp [C_Z6]; linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
    let M_Z : ℝ := C_Z6 ^ (1 / 6 : ℝ) * A * (s + 1) ^ (-(1 : ℝ) / 4)
    have hMZ_pos : 0 < M_Z := by
      dsimp [M_Z]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos hCZ6_pos _) hA_pos)
        (Real.rpow_pos_of_pos hs1_pos _)
    have hMZ6 : M_Z ^ 6 = C_Z6 * A ^ 6 * (s + 1) ^ (-(3 : ℝ) / 2) := by
      have hCZ6_6 : (C_Z6 ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = C_Z6 := by
        have h1 : (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 := by norm_num
        rw [← Real.rpow_natCast (C_Z6 ^ (1 / 6 : ℝ)) 6,
          ← Real.rpow_mul hCZ6_pos.le (1 / 6 : ℝ) ((6 : ℕ) : ℝ), h1, Real.rpow_one]
      have hs1_6 : ((s + 1) ^ (-(1 : ℝ) / 4)) ^ (6 : ℕ) = (s + 1) ^ (-(3 : ℝ) / 2) := by
        have h1 : (-(1 : ℝ) / 4) * ((6 : ℕ) : ℝ) = -(3 : ℝ) / 2 := by norm_num
        rw [← Real.rpow_natCast ((s + 1) ^ (-(1 : ℝ) / 4)) 6,
          ← Real.rpow_mul hs1_pos.le (-(1 : ℝ) / 4) ((6 : ℕ) : ℝ), h1]
      dsimp only [M_Z]
      rw [mul_pow, mul_pow, hCZ6_6, hs1_6]
    have hMZ2 : M_Z ^ 2 * A ^ 2 = C_main * A ^ 4 * (s + 1) ^ (-(1 : ℝ) / 2) := by
      have hCZ6_2 : (C_Z6 ^ (1 / 6 : ℝ)) ^ (2 : ℕ) = C_Z6 ^ (1 / 3 : ℝ) := by
        have h1 : (1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 3 := by norm_num
        rw [← Real.rpow_natCast (C_Z6 ^ (1 / 6 : ℝ)) 2,
          ← Real.rpow_mul hCZ6_pos.le (1 / 6 : ℝ) ((2 : ℕ) : ℝ), h1]
      have hs1_2 : ((s + 1) ^ (-(1 : ℝ) / 4)) ^ (2 : ℕ) = (s + 1) ^ (-(1 : ℝ) / 2) := by
        have h1 : (-(1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = -(1 : ℝ) / 2 := by norm_num
        rw [← Real.rpow_natCast ((s + 1) ^ (-(1 : ℝ) / 4)) 2,
          ← Real.rpow_mul hs1_pos.le (-(1 : ℝ) / 4) ((2 : ℕ) : ℝ), h1]
      dsimp only [M_Z, C_main]
      rw [mul_pow, mul_pow, hCZ6_2, hs1_2]
      ring
    have hrhs_int : IntegrableOn
        (fun y => (1 / 2 : ℝ) * (χ y ^ 2 * gradSq (w s) y) +
          (1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4) * ‖Z y‖ ^ 6 +
          (1 / 3 : ℝ) * (M_Z ^ 2 / A) * ‖U s y‖ ^ 3)
        (ball (0 : Space) R) volume :=
      ((hint_grad.const_mul _).add (hZ_int6.const_mul _)).add (hU_int3.const_mul _)
    have hle := setIntegral_mono_on hint_Rconv_main hrhs_int isOpen_ball.measurableSet fun y _ => by
      have hgs_nn : 0 ≤ gradSq (w s) y := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hin : χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y)) ≤
          ‖Z y‖ * ‖U s y‖ * (χ y * Real.sqrt (gradSq (w s) y)) := by
        have hcs := (abs_real_inner_le_norm (Z y) (fderiv ℝ (w s) y (U s y))).trans
          (mul_le_mul_of_nonneg_left
            (norm_fderiv_apply_le_norm_mul_sqrt_gradSq (w s) y (U s y)) (norm_nonneg _))
        have hχ_le : χ y ^ 2 ≤ χ y := by
          have := mul_le_mul_of_nonneg_left (hχ.le_one y) (hχ.nonneg y)
          simpa [sq] using this
        calc
          χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y))
            ≤ χ y ^ 2 * |inner ℝ (Z y) (fderiv ℝ (w s) y (U s y))| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
          _ ≤ χ y * (‖Z y‖ * (‖U s y‖ * Real.sqrt (gradSq (w s) y))) :=
              mul_le_mul hχ_le hcs (abs_nonneg _) (hχ.nonneg y)
          _ = ‖Z y‖ * ‖U s y‖ * (χ y * Real.sqrt (gradSq (w s) y)) := by ring
      have hyoung := convection_young_pointwise ‖Z y‖ ‖U s y‖
        (χ y * Real.sqrt (gradSq (w s) y)) M_Z A
        (norm_nonneg _) (norm_nonneg _) (mul_nonneg (hχ.nonneg y) (Real.sqrt_nonneg _))
        hMZ_pos hA_pos
      have hq2 : (χ y * Real.sqrt (gradSq (w s) y)) ^ 2 = χ y ^ 2 * gradSq (w s) y := by
        rw [mul_pow, Real.sq_sqrt hgs_nn]
      rw [hq2] at hyoung
      exact hin.trans hyoung
    have hi_Z6c : IntegrableOn
        (fun y => (1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4) * ‖Z y‖ ^ 6)
        (ball (0 : Space) R) volume :=
      hZ_int6.const_mul ((1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4))
    have hi_U3c : IntegrableOn
        (fun y => (1 / 3 : ℝ) * (M_Z ^ 2 / A) * ‖U s y‖ ^ 3)
        (ball (0 : Space) R) volume :=
      hU_int3.const_mul ((1 / 3 : ℝ) * (M_Z ^ 2 / A))
    have hi_gm12 : IntegrableOn
        (fun y => (1 / 2 : ℝ) * (χ y ^ 2 * gradSq (w s) y) +
          (1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4) * ‖Z y‖ ^ 6)
        (ball (0 : Space) R) volume :=
      (hint_grad.const_mul _).add hi_Z6c
    rw [integral_add hi_gm12 hi_U3c,
      integral_add (hint_grad.const_mul _) hi_Z6c,
      integral_const_mul, integral_const_mul, integral_const_mul] at hle
    refine hle.trans ?_
    have hZ_term : (1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4) * (∫ y in ball (0 : Space) R, ‖Z y‖ ^ 6) ≤
        (1 / 6 : ℝ) * (M_Z ^ 2 * A ^ 2) := by
      have hZ_l6' : ∫ y in ball (0 : Space) R, ‖Z y‖ ^ 6 ≤ M_Z ^ 6 := by rwa [hMZ6]
      calc
        (1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4) * (∫ y in ball (0 : Space) R, ‖Z y‖ ^ 6)
          ≤ (1 / 6 : ℝ) * (A ^ 2 / M_Z ^ 4) * M_Z ^ 6 :=
            mul_le_mul_of_nonneg_left hZ_l6' (by positivity)
        _ = (1 / 6 : ℝ) * (M_Z ^ 2 * A ^ 2) := by
            have := hMZ_pos.ne'; field_simp
    have hU_term : (1 / 3 : ℝ) * (M_Z ^ 2 / A) * (∫ y in ball (0 : Space) R, ‖U s y‖ ^ 3) ≤
        (1 / 3 : ℝ) * (M_Z ^ 2 * A ^ 2) := by
      calc
        (1 / 3 : ℝ) * (M_Z ^ 2 / A) * (∫ y in ball (0 : Space) R, ‖U s y‖ ^ 3)
          ≤ (1 / 3 : ℝ) * (M_Z ^ 2 / A) * A ^ 3 :=
            mul_le_mul_of_nonneg_left hU_mass3 (by positivity)
        _ = (1 / 3 : ℝ) * (M_Z ^ 2 * A ^ 2) := by
            have := hA_pos.ne'; field_simp
    have hhalf : (1 / 6 : ℝ) * (M_Z ^ 2 * A ^ 2) + (1 / 3 : ℝ) * (M_Z ^ 2 * A ^ 2) =
        (1 / 2 : ℝ) * C_main * A ^ 4 * (s + 1) ^ (-(1 : ℝ) / 2) := by
      rw [hMZ2]; ring
    linarith
  -- Assemble the four bounds and absorb `(1/2) ∫_{B_R} χ² |∇w|²`:
  refine ⟨hint_dt2, hint_grad, ?_⟩
  rw [integral_const_mul]
  have hconv_main2 :
      2 * (∫ y in ball (0 : Space) R, χ y ^ 2 * inner ℝ (Z y) (fderiv ℝ (w s) y (U s y))) ≤
        (∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y) +
          C_main * A ^ 4 * (s + 1) ^ (-(1 : ℝ) / 2) := by
    have h2 := mul_le_mul_of_nonneg_left hbound_conv_main (by norm_num : (0 : ℝ) ≤ 2)
    have h2eq : 2 * ((1 / 2 : ℝ) * (∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y) +
        (1 / 2 : ℝ) * C_main * A ^ 4 * (s + 1) ^ (-(1 : ℝ) / 2)) =
      (∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y) +
        C_main * A ^ 4 * (s + 1) ^ (-(1 : ℝ) / 2) := by ring
    linarith
  have hClap_eq :
      2 * ((C₁ ^ 2 + C₂) * ((2 / 3 : ℝ) * C_w3 + 4 * Real.pi / 9) * (A ^ 2 / R)) =
        C_lap * (A ^ 2 / R) := by
    dsimp only [C_lap]; ring
  have hCsub_eq :
      2 * (2 * C₁ * ((2 / 3 : ℝ) * (C_P + 1) ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * C_w3) * (A ^ 3 / R)) +
      2 * (C₁ * ((1 / 3 : ℝ) * (1 + 2 * C_w3) +
        (2 / 3 : ℝ) * (1 + C_w3 + C_ext3) +
        (2 / 3 : ℝ) * (1 + C_w3 + C_b3)) * (A ^ 3 / R)) =
        C_sub * (A ^ 3 / R) := by
    dsimp only [C_sub]; ring
  linarith [hspatial_id, hbound_lap, hbound_press, hbound_conv_cut, hconv_main2,
    hClap_eq, hCsub_eq]

/-! ## Time integration from `s = -1` and local remainder energy estimate (6.4) -/

lemma intervalIntegral_inv_sqrt_le_two {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    ∫ s in (-1 : ℝ)..t, (s + 1) ^ (-(1 : ℝ) / 2) ≤ 2 := by
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) 1]
  norm_num
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num
  have ht0 : 0 ≤ t + 1 := by linarith [ht.1]
  have ht1 : t + 1 ≤ 1 := by linarith [ht.2]
  have hrpow : (t + 1) ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht0 ht1 (by norm_num)
  linarith

lemma intervalIntegrable_inv_sqrt {t : ℝ} (_ht : t ∈ Icc (-1 : ℝ) 0) :
    IntervalIntegrable (fun s : ℝ => (s + 1) ^ (-(1 : ℝ) / 2)) volume (-1) t := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) volume ((-1 : ℝ) + 1) (t + 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa using h1.comp_add_right 1

/-- Fundamental Theorem of Calculus for the cutoff kinetic energy
`E(s) = ∫_{B_R} ‖χ(y) w(s, y)‖² dy` on `[-1, t]` for smooth fields vanishing at `s = -1`. -/
lemma cutoff_kinetic_energy_ftc {w : Velocity} {χ : Space → ℝ} {R : ℝ}
    (_hR : 0 < R) (hχ_smooth : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : Space) R)
    (hw_smooth : smooth w (ball (0 : Space) R) (Icc (-1) 0))
    (hw_init : ∀ y ∈ ball (0 : Space) R, w (-1) y = 0) :
    ∃ E' : ℝ → ℝ,
      ContinuousOn E' (Icc (-1) 0) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 0,
        E' s = ∫ y in ball (0 : Space) R,
          2 * (χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y))) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0,
        ∫ s in (-1 : ℝ)..t, E' s = energy (fun y => χ y • w t y) (ball (0 : Space) R)) := by
  let S : Set (ℝ × Space) := Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) R
  have hS_uniq : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (by norm_num)).prod isOpen_ball.uniqueDiffOn
  let Φ : ℝ × Space → ℝ := fun p => χ p.2 ^ 2 * ‖w p.1 p.2‖ ^ 2
  have hΦ_cd : ContDiffOn ℝ ∞ Φ S := by
    have hχ_p : ContDiffOn ℝ ∞ (fun p : ℝ × Space => χ p.2 ^ 2) S :=
      ((hχ_smooth.comp contDiff_snd).pow 2).contDiffOn
    have hw_c : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun p : ℝ × Space => w p.1 p.2 k) S :=
      fun k => (coordCLM k).contDiff.comp_contDiffOn hw_smooth
    have hnorm2 : ContDiffOn ℝ ∞ (fun p : ℝ × Space => ‖w p.1 p.2‖ ^ 2) S := by
      have heq : (fun p : ℝ × Space => ‖w p.1 p.2‖ ^ 2) =
          fun p => (w p.1 p.2 0) ^ 2 + (w p.1 p.2 1) ^ 2 + (w p.1 p.2 2) ^ 2 := by
        ext p; rw [norm_sq_eq_sum_three]
      rw [heq]
      exact (((hw_c 0).pow 2).add ((hw_c 1).pow 2)).add ((hw_c 2).pow 2)
    exact hχ_p.mul hnorm2
  let Φ_t : ℝ × Space → ℝ :=
    fun p => (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space))) (fderivWithin ℝ Φ S p)
  have hΦt_cont : ContinuousOn Φ_t S :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space))).continuous.comp_continuousOn
      ((hΦ_cd.of_le (m := 1) (by simp)).continuousOn_fderivWithin hS_uniq le_rfl)
  let K : Set Space := tsupport χ
  have hK_closed : IsClosed K := isClosed_tsupport χ
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset hK_closed
      (hχ_supp.trans ball_subset_closedBall)
  have hIK_sub : Icc (-1 : ℝ) 0 ×ˢ K ⊆ S := Set.prod_mono Subset.rfl hχ_supp
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod hK_compact).exists_bound_of_continuousOn
    (hΦ_cd.continuousOn.mono hIK_sub)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod hK_compact).exists_bound_of_continuousOn
    (hΦt_cont.mono hIK_sub)
  let B₀ : ℝ := max M₀ 0
  let B₁ : ℝ := max M₁ 0
  have hΦ_zero_off : ∀ s : ℝ, ∀ y ∉ K, Φ (s, y) = 0 := by
    intro s y hy
    have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [Φ, h0]
  have hΦt_zero_off : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R, y ∉ K → Φ_t (s, y) = 0 := by
    intro s _hs y _hy hnotK
    have hev : Φ =ᶠ[𝓝[S] (s, y)] (fun _ => (0 : ℝ)) := by
      refine ( ?_ : Φ =ᶠ[𝓝 (s, y)] (fun _ => (0 : ℝ))).filter_mono nhdsWithin_le_nhds
      filter_upwards [(isOpen_univ.prod hK_closed.isOpen_compl).mem_nhds ⟨mem_univ s, hnotK⟩]
        with p hp
      exact hΦ_zero_off p.1 p.2 hp.2
    dsimp [Φ_t]
    rw [hev.fderivWithin_eq (hΦ_zero_off s y hnotK)]
    simp
  have hbound_int : ∀ (B : ℝ), IntegrableOn (fun _ : Space => B) (ball (0 : Space) R) volume :=
    fun _ => integrableOn_const (by rw [EuclideanSpace.volume_ball_fin_three]; finiteness)
  -- Define `E(s)` and `E'(s)`:
  let E_fn : ℝ → ℝ := fun s => ∫ y in ball (0 : Space) R, Φ (s, y)
  let E' : ℝ → ℝ := fun s => ∫ y in ball (0 : Space) R, Φ_t (s, y)
  have hE_eq : ∀ s : ℝ, E_fn s = energy (fun y => χ y • w s y) (ball (0 : Space) R) := by
    intro s
    unfold E_fn energy
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y _ => ?_
    simp [Φ, norm_smul, mul_pow]
  have hE_cont : ContinuousOn E_fn (Icc (-1) 0) := by
    refine continuousOn_of_dominated (bound := fun _ => B₀) ?_ ?_ (hbound_int B₀) ?_
    · intro s hs
      have hcy : ContinuousOn (fun y => Φ (s, y)) (ball (0 : Space) R) :=
        hΦ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨hs, hy⟩)
      exact hcy.aestronglyMeasurable isOpen_ball.measurableSet
    · intro s hs
      refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
      by_cases hyK : y ∈ K
      · exact (hM₀ (s, y) ⟨hs, hyK⟩).trans (le_max_left M₀ 0)
      · rw [hΦ_zero_off s y hyK, norm_zero]; exact le_max_right M₀ 0
    · refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
      exact hΦ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, hy⟩)
  have hE'_cont : ContinuousOn E' (Icc (-1) 0) := by
    refine continuousOn_of_dominated (bound := fun _ => B₁) ?_ ?_ (hbound_int B₁) ?_
    · intro s hs
      have hcy : ContinuousOn (fun y => Φ_t (s, y)) (ball (0 : Space) R) :=
        hΦt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨hs, hy⟩)
      exact hcy.aestronglyMeasurable isOpen_ball.measurableSet
    · intro s hs
      refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
      by_cases hyK : y ∈ K
      · exact (hM₁ (s, y) ⟨hs, hyK⟩).trans (le_max_left M₁ 0)
      · rw [hΦt_zero_off s hs y hy hyK, norm_zero]; exact le_max_right M₁ 0
    · refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
      exact hΦt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, hy⟩)
  -- Pointwise time derivative formula on `(-1, 0) × B_R`:
  have hΦt_eq_inner : ∀ s ∈ Ioo (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R,
      HasDerivAt (fun σ => Φ (σ, y)) (Φ_t (s, y)) s ∧
        Φ_t (s, y) = 2 * (χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)) := by
    intro s hs y hy
    have hnhds : S ∈ 𝓝 (s, y) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨hs, hy⟩)
        (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hΦ_diff : DifferentiableAt ℝ Φ (s, y) :=
      (hΦ_cd.contDiffAt hnhds).differentiableAt (by simp)
    have hfw : fderivWithin ℝ Φ S (s, y) = fderiv ℝ Φ (s, y) :=
      fderivWithin_of_mem_nhds hnhds
    have hcurve : HasDerivAt (fun σ : ℝ => (σ, y)) ((1 : ℝ), (0 : Space)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hd1 : HasDerivAt (fun σ => Φ (σ, y)) (Φ_t (s, y)) s := by
      dsimp [Φ_t]
      rw [hfw]
      exact hΦ_diff.hasFDerivAt.comp_hasDerivAt s hcurve
    have hw_t_diff : DifferentiableAt ℝ (fun σ => w σ y) s := by
      change DifferentiableAt ℝ (Function.uncurry w ∘ fun σ : ℝ => (σ, y)) s
      exact ((hw_smooth.contDiffAt hnhds).differentiableAt (by simp)).comp s hcurve.differentiableAt
    have hd_coord : ∀ k : Fin 3,
        HasDerivAt (fun σ => (w σ y k) ^ 2) (2 * (deriv (fun σ => w σ y) s k * w s y k)) s := by
      intro k
      have hk : HasDerivAt (fun σ => w σ y k) (deriv (fun σ => w σ y) s k) s := by
        change HasDerivAt ((coordCLM k) ∘ fun σ => w σ y) ((coordCLM k) (deriv (fun σ => w σ y) s)) s
        exact (coordCLM k).hasFDerivAt.comp_hasDerivAt s hw_t_diff.hasDerivAt
      convert hk.pow 2 using 1
      ring
    have hd_norm2 : HasDerivAt (fun σ => ‖w σ y‖ ^ 2)
        (2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)) s := by
      have heq : (fun σ => ‖w σ y‖ ^ 2) =
          fun σ => (w σ y 0) ^ 2 + (w σ y 1) ^ 2 + (w σ y 2) ^ 2 := by
        ext σ; rw [norm_sq_eq_sum_three]
      rw [heq, inner_eq_sum_three]
      convert ((hd_coord 0).add (hd_coord 1)).add (hd_coord 2) using 1
      ring
    have hd2 : HasDerivAt (fun σ => Φ (σ, y))
        (2 * (χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y))) s := by
      dsimp [Φ]
      convert hd_norm2.const_mul (χ y ^ 2) using 1
      ring
    exact ⟨hd1, hd1.unique hd2⟩
  have hE'_formula : ∀ s ∈ Ioo (-1 : ℝ) 0,
      E' s = ∫ y in ball (0 : Space) R,
        2 * (χ y ^ 2 * inner ℝ (deriv (fun σ => w σ y) s) (w s y)) := by
    intro s hs
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy => ?_
    exact (hΦt_eq_inner s hs y hy).2
  have hE_deriv : ∀ s ∈ Ioo (-1 : ℝ) 0, HasDerivAt E_fn (E' s) s := by
    intro s₀ hs₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y => Φ (s, y)) (F' := fun s y => Φ_t (s, y))
      (s := Ioo (-1 : ℝ) 0) (bound := fun _ => B₁)
      (isOpen_Ioo.mem_nhds hs₀) ?_ ?_ ?_ ?_ (hbound_int B₁) ?_).2
    · filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
      have hcy : ContinuousOn (fun y => Φ (s, y)) (ball (0 : Space) R) :=
        hΦ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨Ioo_subset_Icc_self hs, hy⟩)
      exact hcy.aestronglyMeasurable isOpen_ball.measurableSet
    · refine (integrable_of_continuousOn_ball_of_zero_off hK_closed hχ_supp ?_ ?_).integrableOn
      · exact hΦ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨Ioo_subset_Icc_self hs₀, hy⟩)
      · exact hΦ_zero_off s₀
    · have hcy : ContinuousOn (fun y => Φ_t (s₀, y)) (ball (0 : Space) R) :=
        hΦt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨Ioo_subset_Icc_self hs₀, hy⟩)
      exact hcy.aestronglyMeasurable isOpen_ball.measurableSet
    · refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy s hs => ?_
      have hs_cc := Ioo_subset_Icc_self hs
      by_cases hyK : y ∈ K
      · exact (hM₁ (s, y) ⟨hs_cc, hyK⟩).trans (le_max_left M₁ 0)
      · rw [hΦt_zero_off s hs_cc y hy hyK, norm_zero]; exact le_max_right M₁ 0
    · refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy s hs => ?_
      exact (hΦt_eq_inner s hs y hy).1
  have hE_init : E_fn (-1) = 0 := by
    rw [hE_eq (-1)]
    unfold energy
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    simp [hw_init y hy]
  refine ⟨E', hE'_cont, hE'_formula, fun t ht => ?_⟩
  have hint_E' : IntervalIntegrable E' volume (-1) t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact hE'_cont.mono (Icc_subset_Icc_right ht.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hE_cont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hE_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) hint_E',
    hE_init, sub_zero, hE_eq t]

/-- Continuity in time of the spatial gradient dissipation `s ↦ ∫_{B_R} χ² |∇w(s)|²`. -/
lemma continuousOn_cutoff_gradSq_integral {w : Velocity} {χ : Space → ℝ} {R : ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : Space) R)
    (hw_smooth : smooth w (ball (0 : Space) R) (Icc (-1) 0)) :
    ContinuousOn (fun s => ∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y) (Icc (-1) 0) := by
  let S : Set (ℝ × Space) := Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) R
  have hS_uniq : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (by norm_num)).prod isOpen_ball.uniqueDiffOn
  have hfw_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry w) S) S :=
    (hw_smooth.of_le (m := 1) (by simp)).continuousOn_fderivWithin hS_uniq le_rfl
  let Ψ : ℝ × Space → ℝ := fun p =>
    χ p.2 ^ 2 * ∑ i : Fin 3, ‖fderivWithin ℝ (Function.uncurry w) S p (0, direction i)‖ ^ 2
  have hΨ_cont : ContinuousOn Ψ S := by
    have h_i : ∀ i : Fin 3, ContinuousOn
        (fun p => ‖fderivWithin ℝ (Function.uncurry w) S p (0, direction i)‖ ^ 2) S := fun i =>
      (((ContinuousLinearMap.apply ℝ Space ((0 : ℝ), direction i)).continuous.comp_continuousOn
        hfw_cont).norm).pow 2
    have heq : Ψ = fun p => χ p.2 ^ 2 *
        (‖fderivWithin ℝ (Function.uncurry w) S p (0, direction 0)‖ ^ 2 +
         ‖fderivWithin ℝ (Function.uncurry w) S p (0, direction 1)‖ ^ 2 +
         ‖fderivWithin ℝ (Function.uncurry w) S p (0, direction 2)‖ ^ 2) := by
      ext p; simp [Ψ, Fin.sum_univ_three]
    rw [heq]
    exact ((hχ_smooth.comp contDiff_snd).pow 2).continuous.continuousOn.mul
      (((h_i 0).add (h_i 1)).add (h_i 2))
  have hΨ_eq : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) R,
      Ψ (s, y) = χ y ^ 2 * gradSq (w s) y := by
    intro s hs y hy
    dsimp [Ψ, gradSq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    have hdiff_within : DifferentiableWithinAt ℝ (Function.uncurry w) S (s, y) :=
      (hw_smooth (s, y) ⟨hs, hy⟩).differentiableWithinAt (by simp)
    have hmap : MapsTo (fun z : Space => (s, z)) (ball (0 : Space) R) S :=
      fun z hz => ⟨hs, hz⟩
    have hinr : HasFDerivWithinAt (fun z : Space => (s, z))
        (ContinuousLinearMap.inr ℝ ℝ Space) (ball (0 : Space) R) y :=
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)).hasFDerivWithinAt
    have hcomp := hdiff_within.hasFDerivWithinAt.comp y hinr hmap
    have hopen : HasFDerivAt (w s)
        ((fderivWithin ℝ (Function.uncurry w) S (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) y :=
      hcomp.hasFDerivAt (isOpen_ball.mem_nhds hy)
    dsimp [dx]
    rw [hopen.fderiv]
    rfl
  let K : Set Space := tsupport χ
  have hK_closed : IsClosed K := isClosed_tsupport χ
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset hK_closed
      (hχ_supp.trans ball_subset_closedBall)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK_compact).exists_bound_of_continuousOn
    (hΨ_cont.mono (Set.prod_mono Subset.rfl hχ_supp))
  let B : ℝ := max M 0
  have hbound_int : IntegrableOn (fun _ : Space => B) (ball (0 : Space) R) volume :=
    integrableOn_const (by rw [EuclideanSpace.volume_ball_fin_three]; finiteness)
  have hcont_Ψ_int : ContinuousOn (fun s => ∫ y in ball (0 : Space) R, Ψ (s, y)) (Icc (-1) 0) := by
    refine continuousOn_of_dominated (bound := fun _ => B) ?_ ?_ hbound_int ?_
    · intro s hs
      have hcy : ContinuousOn (fun y => Ψ (s, y)) (ball (0 : Space) R) :=
        hΨ_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hs, hy⟩)
      exact hcy.aestronglyMeasurable isOpen_ball.measurableSet
    · intro s hs
      refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
      by_cases hyK : y ∈ K
      · exact (hM (s, y) ⟨hs, hyK⟩).trans (le_max_left M 0)
      · have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hyK
        simp [Ψ, h0, B]
    · refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
      exact hΨ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, hy⟩)
  refine hcont_Ψ_int.congr fun s hs => ?_
  exact setIntegral_congr_fun isOpen_ball.measurableSet fun y hy => (hΨ_eq s hs y hy).symm

/-- **Main parametric energy estimate (6.4)** for `w = V - e` on `B_R × [-1, 0]`,
independent of the ball radius `R ≥ A ≥ 2`:
both every time-slice kinetic energy `‖χ w(t)‖₂²` and the integrated cutoff dissipation
`∫_{-1}^0 ‖χ ∇w(s)‖₂² ds` are controlled by `C (1 + A)⁴`. -/
theorem localRemainder_energy_bound_of_cutoffs
    {U : Velocity} {P₀ : Pressure} {b : Velocity}
    {ζ χ : Space → ℝ} {R A C_P C_harm C_ζ C_heat C₁ C₂ : ℝ}
    (hCP : 0 ≤ C_P) (hCharm : 0 ≤ C_harm)
    (hC_ζ : 0 < C_ζ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hζ : IsSliceCutoff ζ) (hgrad_ζ : ∀ z, ‖grad ζ z‖ ≤ C_ζ)
    (H_heat : HeatSemigroupTextbook C_heat)
    (hA : 2 ≤ A) (hAR : A ≤ R)
    (hχ : IsEnergyCutoff χ R C₁ C₂)
    (H : HarmonicCorrectionSetup U P₀ b R A C_P C_harm) :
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
    let w := localRemainder U b ζ R
    0 < C_tot ∧
      (∀ s ∈ Icc (-1 : ℝ) 0,
        energy (fun y => χ y • w s y) (ball (0 : Space) R) +
          (∫ σ in Icc (-1 : ℝ) 0, ∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w σ) y) ≤
          C_tot * (1 + A) ^ 4) ∧
      sSup ((fun s => energy (fun y => χ y • w s y) univ) '' Icc (-1 : ℝ) 0) +
        (∫ σ in Icc (-1 : ℝ) 0, ∫ y : Space, χ y ^ 2 * gradSq (w σ) y) ≤
        C_tot * (1 + A) ^ 4 := by
  intro C_ext3 C_b3 C_w3 C_Z6 C_lap C_sub C_tot w
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hCZ6_pos : 0 < C_Z6 := by
    dsimp [C_Z6]; have := H_heat.C_heat_pos; positivity
  have hClap_nn : 0 ≤ C_lap := by dsimp [C_lap, C_w3, C_b3, C_ext3]; positivity
  have hCsub_nn : 0 ≤ C_sub := by dsimp [C_sub, C_w3, C_b3, C_ext3]; positivity
  have hCtot_pos : 0 < C_tot := by
    dsimp [C_tot]; positivity
  have hw_smooth := localRemainder_smooth hR_pos hζ H_heat H
  have hw_init := localRemainder_init_eq_zero hR_pos hζ H
  obtain ⟨E', hE'_cont, hE'_eq, hE'_ftc⟩ :=
    cutoff_kinetic_energy_ftc hR_pos hχ.smooth hχ.tsupport_subset hw_smooth hw_init
  let D : ℝ → ℝ := fun s => ∫ y in ball (0 : Space) R, χ y ^ 2 * gradSq (w s) y
  have hD_cont : ContinuousOn D (Icc (-1) 0) :=
    continuousOn_cutoff_gradSq_integral hχ.smooth hχ.tsupport_subset hw_smooth
  have hD_nn : ∀ s : ℝ, 0 ≤ D s := fun s =>
    setIntegral_nonneg isOpen_ball.measurableSet fun y _ =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hrate := localRemainder_instantaneous_energy_rate
    hA hAR hCP hCharm hC_ζ hC₁ hC₂ hζ hgrad_ζ hχ H_heat H
  let M_half : ℝ := (C_lap + C_sub + 2 * C_Z6 ^ (1 / 3 : ℝ)) * (1 + A) ^ 4
  -- Integrate `E'(s) + D(s)` on `(-1)..t` for every `t ∈ [-1, 0]`:
  have hslice_bound : ∀ t ∈ Icc (-1 : ℝ) 0,
      energy (fun y => χ y • w t y) (ball (0 : Space) R) + (∫ s in (-1 : ℝ)..t, D s) ≤ M_half := by
    intro t ht
    have hint_E' : IntervalIntegrable E' volume (-1) t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht.1]
      exact hE'_cont.mono (Icc_subset_Icc_right ht.2)
    have hint_D : IntervalIntegrable D volume (-1) t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht.1]
      exact hD_cont.mono (Icc_subset_Icc_right ht.2)
    let rhs_fn : ℝ → ℝ := fun s =>
      C_lap * (A ^ 2 / R) + C_sub * (A ^ 3 / R) +
        C_Z6 ^ (1 / 3 : ℝ) * A ^ 4 * (s + 1) ^ (-(1 : ℝ) / 2)
    have hint_rhs : IntervalIntegrable rhs_fn volume (-1) t := by
      have h1 : IntervalIntegrable
          (fun _ : ℝ => C_lap * (A ^ 2 / R) + C_sub * (A ^ 3 / R)) volume (-1) t :=
        intervalIntegrable_const
      have h2 : IntervalIntegrable
          (fun s : ℝ => (C_Z6 ^ (1 / 3 : ℝ) * A ^ 4) * (s + 1) ^ (-(1 : ℝ) / 2)) volume (-1) t :=
        (intervalIntegrable_inv_sqrt ht).const_mul _
      simpa [rhs_fn, mul_assoc] using h1.add h2
    rw [← hE'_ftc t ht, ← intervalIntegral.integral_add hint_E' hint_D]
    have hint_le : (∫ s in (-1 : ℝ)..t, (E' s + D s)) ≤ ∫ s in (-1 : ℝ)..t, rhs_fn s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hInt_lhs_Ioo : IntegrableOn (fun s => E' s + D s) (Ioo (-1 : ℝ) t) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          (hint_E'.add hint_D)).mono_set Ioo_subset_Ioc_self
      have hInt_rhs_Ioo : IntegrableOn rhs_fn (Ioo (-1 : ℝ) t) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          hint_rhs).mono_set Ioo_subset_Ioc_self
      refine setIntegral_mono_on hInt_lhs_Ioo hInt_rhs_Ioo measurableSet_Ioo fun s hs => ?_
      have hs_Ioo : s ∈ Ioo (-1 : ℝ) 0 := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      rw [hE'_eq s hs_Ioo]
      exact (hrate s hs_Ioo).2.2
    refine hint_le.trans ?_
    have hint_c : IntervalIntegrable
        (fun _ : ℝ => C_lap * (A ^ 2 / R) + C_sub * (A ^ 3 / R)) volume (-1) t :=
      intervalIntegrable_const
    have hint_r : IntervalIntegrable
        (fun s : ℝ => (C_Z6 ^ (1 / 3 : ℝ) * A ^ 4) * (s + 1) ^ (-(1 : ℝ) / 2)) volume (-1) t :=
      (intervalIntegrable_inv_sqrt ht).const_mul _
    have hsplit_rhs : (∫ s in (-1 : ℝ)..t, rhs_fn s) =
        (t + 1) * (C_lap * (A ^ 2 / R) + C_sub * (A ^ 3 / R)) +
          (C_Z6 ^ (1 / 3 : ℝ) * A ^ 4) * (∫ s in (-1 : ℝ)..t, (s + 1) ^ (-(1 : ℝ) / 2)) := by
      have heq_fn : rhs_fn = fun s =>
          (C_lap * (A ^ 2 / R) + C_sub * (A ^ 3 / R)) +
            (C_Z6 ^ (1 / 3 : ℝ) * A ^ 4) * (s + 1) ^ (-(1 : ℝ) / 2) := by
        ext s; dsimp [rhs_fn]
      rw [heq_fn, intervalIntegral.integral_add hint_c hint_r,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    rw [hsplit_rhs]
    have ht1_le : t + 1 ≤ 1 := by linarith [ht.2]
    have ht1_nn : 0 ≤ t + 1 := by linarith [ht.1]
    have hA2R : A ^ 2 / R ≤ (1 + A) ^ 4 := by
      have h1 : A ^ 2 / R ≤ A ^ 2 := div_le_self (by positivity) hR1
      have h2 : A ^ 2 ≤ (1 + A) ^ 4 := by nlinarith
      exact h1.trans h2
    have hA3R : A ^ 3 / R ≤ (1 + A) ^ 4 := by
      have h1 : A ^ 3 / R ≤ A ^ 3 := div_le_self (by positivity) hR1
      have h2 : A ^ 3 ≤ (1 + A) ^ 4 := by nlinarith
      exact h1.trans h2
    have hA4 : A ^ 4 ≤ (1 + A) ^ 4 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hsqrt_int := intervalIntegral_inv_sqrt_le_two ht
    have hpart1 : (t + 1) * (C_lap * (A ^ 2 / R) + C_sub * (A ^ 3 / R)) ≤
        (C_lap + C_sub) * (1 + A) ^ 4 := by
      have hinner : C_lap * (A ^ 2 / R) + C_sub * (A ^ 3 / R) ≤
          (C_lap + C_sub) * (1 + A) ^ 4 := by nlinarith
      calc
        (t + 1) * (C_lap * (A ^ 2 / R) + C_sub * (A ^ 3 / R))
          ≤ 1 * ((C_lap + C_sub) * (1 + A) ^ 4) :=
            mul_le_mul ht1_le hinner (by positivity) zero_le_one
        _ = (C_lap + C_sub) * (1 + A) ^ 4 := one_mul _
    have hpart2 : (C_Z6 ^ (1 / 3 : ℝ) * A ^ 4) *
        (∫ s in (-1 : ℝ)..t, (s + 1) ^ (-(1 : ℝ) / 2)) ≤
        2 * C_Z6 ^ (1 / 3 : ℝ) * (1 + A) ^ 4 := by
      calc
        (C_Z6 ^ (1 / 3 : ℝ) * A ^ 4) * (∫ s in (-1 : ℝ)..t, (s + 1) ^ (-(1 : ℝ) / 2))
          ≤ (C_Z6 ^ (1 / 3 : ℝ) * (1 + A) ^ 4) * 2 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hA4 (by positivity))
              hsqrt_int
              (intervalIntegral.integral_nonneg ht.1 fun s hs =>
                Real.rpow_nonneg (by linarith [hs.1]) _)
              (by positivity)
        _ = 2 * C_Z6 ^ (1 / 3 : ℝ) * (1 + A) ^ 4 := by ring
    dsimp [M_half]
    linarith
  -- Deduce kinetic energy bound at every `s ∈ [-1, 0]` and dissipation bound on `[-1, 0]`:
  have hkin_each : ∀ s ∈ Icc (-1 : ℝ) 0,
      energy (fun y => χ y • w s y) (ball (0 : Space) R) ≤ M_half := by
    intro s hs
    have hD_int_nn : 0 ≤ ∫ σ in (-1 : ℝ)..s, D σ :=
      intervalIntegral.integral_nonneg hs.1 fun σ _ => hD_nn σ
    linarith [hslice_bound s hs]
  have hdiss_all : (∫ σ in Icc (-1 : ℝ) 0, D σ) ≤ M_half := by
    have h0 := hslice_bound 0 (by simp)
    have hkin0_nn : 0 ≤ energy (fun y => χ y • w 0 y) (ball (0 : Space) R) :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ => sq_nonneg _
    have heq_Icc : (∫ σ in Icc (-1 : ℝ) 0, D σ) = ∫ σ in (-1 : ℝ)..0, D σ := by
      rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Icc_eq_integral_Ioc]
    linarith
  have hball_eq_univ_kin : ∀ s : ℝ,
      energy (fun y => χ y • w s y) univ =
        energy (fun y => χ y • w s y) (ball (0 : Space) R) := by
    intro s
    unfold energy
    rw [Measure.restrict_univ, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.tsupport_subset h))
    simp [h0]
  have hball_eq_univ_diss : ∀ σ : ℝ,
      (∫ y : Space, χ y ^ 2 * gradSq (w σ) y) = D σ := by
    intro σ
    dsimp [D]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.tsupport_subset h))
    simp [h0]
  have h2M : 2 * M_half ≤ C_tot * (1 + A) ^ 4 := by
    dsimp [M_half, C_tot]
    have : 0 ≤ (1 + A) ^ 4 := by positivity
    nlinarith
  refine ⟨hCtot_pos, ?_, ?_⟩
  · intro s hs
    linarith [hkin_each s hs, hdiss_all]
  · simp_rw [hball_eq_univ_kin, hball_eq_univ_diss]
    have hne : ((fun s => energy (fun y => χ y • w s y) (ball (0 : Space) R)) ''
        Icc (-1 : ℝ) 0).Nonempty :=
      ⟨_, ⟨0, by simp, rfl⟩⟩
    have hsup_le : sSup ((fun s => energy (fun y => χ y • w s y) (ball (0 : Space) R)) ''
        Icc (-1 : ℝ) 0) ≤ M_half := by
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hkin_each s hs
    linarith [hsup_le, hdiss_all]

/-- **Theorem (Equation 6.4 of Section 6)**:
Using the explicit slice cutoff `sliceCutoff` and large-ball cutoff `energyCutoff R`,
there is a constant `C > 0` (independent of `R` and `A`) such that for all `2 ≤ A ≤ R` and
any flow `(U, P₀, b)` satisfying `HarmonicCorrectionSetup`, the remainder
`w = localRemainder U b sliceCutoff R` satisfies
`sup_{s ∈ [-1, 0]} ‖χ_R w(s)‖₂² + ∫_{-1}^0 ‖χ_R ∇w(s)‖₂² ds ≤ C (1 + A)⁴`,
and in particular on the inner ball `B_{3R/4}` (where `χ_R ≡ 1`)
`∀ s ∈ [-1, 0], ∫_{B_{3R/4}} ‖w(s)‖² + ∫_{-1}^0 ∫_{B_{3R/4}} |∇w|² ≤ C (1 + A)⁴`. -/
theorem localRemainder_energy_estimate
    {C_P C_harm C_heat : ℝ} (hCP : 0 ≤ C_P) (hCharm : 0 ≤ C_harm)
    (H_heat : HeatSemigroupTextbook C_heat) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R A : ℝ), 2 ≤ A → A ≤ R →
      ∀ (U : Velocity) (P₀ : Pressure) (b : Velocity),
        HarmonicCorrectionSetup U P₀ b R A C_P C_harm →
        let χ := energyCutoff R
        let w := localRemainder U b sliceCutoff R
        sSup ((fun s => energy (fun y => χ y • w s y) univ) '' Icc (-1 : ℝ) 0) +
          (∫ σ in Icc (-1 : ℝ) 0, ∫ y : Space, χ y ^ 2 * gradSq (w σ) y) ≤
          C * (1 + A) ^ 4 ∧
        (∀ s ∈ Icc (-1 : ℝ) 0,
          energy (w s) (ball (0 : Space) (3 * R / 4)) +
            (∫ σ in Icc (-1 : ℝ) 0, ∫ y in ball (0 : Space) (3 * R / 4), gradSq (w σ) y) ≤
            C * (1 + A) ^ 4) := by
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
  refine ⟨hmain.2.2, fun s hs => ?_⟩
  have hsub_inner : ball (0 : Space) (3 * R / 4) ⊆ ball (0 : Space) R :=
    ball_subset_ball (by linarith)
  have hw_smooth := localRemainder_smooth hR_pos hζ H_heat H
  have hkin_inner : energy (localRemainder U b sliceCutoff R s) (ball (0 : Space) (3 * R / 4)) ≤
      energy (fun y => energyCutoff R y • localRemainder U b sliceCutoff R s y)
        (ball (0 : Space) R) := by
    have heq_on : energy (localRemainder U b sliceCutoff R s) (ball (0 : Space) (3 * R / 4)) =
        energy (fun y => energyCutoff R y • localRemainder U b sliceCutoff R s y)
          (ball (0 : Space) (3 * R / 4)) := by
      unfold energy
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy => ?_
      dsimp only
      rw [hχ.eq_one y hy, one_smul]
    rw [heq_on]
    have hint_R : IntegrableOn
        (fun y => ‖energyCutoff R y • localRemainder U b sliceCutoff R s y‖ ^ 2)
        (ball (0 : Space) R) volume := by
      refine (integrable_of_continuousOn_ball_of_zero_off (isClosed_tsupport (energyCutoff R))
        hχ.tsupport_subset ?_ ?_).integrableOn
      · exact ((hχ.smooth.continuous.continuousOn.smul
          (slice_contDiffOn hw_smooth hs).continuousOn).norm).pow 2
      · intro y hy; simp [image_eq_zero_of_notMem_tsupport hy]
    exact setIntegral_mono_set hint_R (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hy => hsub_inner hy)
  have hdiss_inner :
      (∫ σ in Icc (-1 : ℝ) 0,
        ∫ y in ball (0 : Space) (3 * R / 4), gradSq (localRemainder U b sliceCutoff R σ) y) ≤
        ∫ σ in Icc (-1 : ℝ) 0,
          ∫ y in ball (0 : Space) R,
            energyCutoff R y ^ 2 * gradSq (localRemainder U b sliceCutoff R σ) y := by
    have hD_cont := continuousOn_cutoff_gradSq_integral hχ.smooth hχ.tsupport_subset hw_smooth
    have hint_rhs : IntegrableOn
        (fun σ => ∫ y in ball (0 : Space) R,
          energyCutoff R y ^ 2 * gradSq (localRemainder U b sliceCutoff R σ) y)
        (Icc (-1 : ℝ) 0) volume := hD_cont.integrableOn_Icc
    let S : Set (ℝ × Space) := Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) R
    have hS_uniq : UniqueDiffOn ℝ S :=
      (uniqueDiffOn_Icc (by norm_num)).prod isOpen_ball.uniqueDiffOn
    have hfw_cont : ContinuousOn
        (fderivWithin ℝ (Function.uncurry (localRemainder U b sliceCutoff R)) S) S :=
      (hw_smooth.of_le (m := 1) (by simp)).continuousOn_fderivWithin hS_uniq le_rfl
    let Ψ : ℝ × Space → ℝ := fun p =>
      energyCutoff R p.2 ^ 2 * ∑ i : Fin 3,
        ‖fderivWithin ℝ (Function.uncurry (localRemainder U b sliceCutoff R)) S p
          (0, direction i)‖ ^ 2
    have hΨ_cont : ContinuousOn Ψ S := by
      have h_i : ∀ i : Fin 3, ContinuousOn
          (fun p => ‖fderivWithin ℝ (Function.uncurry (localRemainder U b sliceCutoff R)) S p
            (0, direction i)‖ ^ 2) S := fun i =>
        (((ContinuousLinearMap.apply ℝ Space ((0 : ℝ), direction i)).continuous.comp_continuousOn
          hfw_cont).norm).pow 2
      have heq : Ψ = fun p => energyCutoff R p.2 ^ 2 *
          (‖fderivWithin ℝ (Function.uncurry (localRemainder U b sliceCutoff R)) S p
            (0, direction 0)‖ ^ 2 +
           ‖fderivWithin ℝ (Function.uncurry (localRemainder U b sliceCutoff R)) S p
            (0, direction 1)‖ ^ 2 +
           ‖fderivWithin ℝ (Function.uncurry (localRemainder U b sliceCutoff R)) S p
            (0, direction 2)‖ ^ 2) := by
        ext p; simp [Ψ, Fin.sum_univ_three]
      rw [heq]
      exact ((hχ.smooth.comp contDiff_snd).pow 2).continuous.continuousOn.mul
        (((h_i 0).add (h_i 1)).add (h_i 2))
    have hΨ_eq : ∀ σ ∈ Icc (-1 : ℝ) 0, ∀ y ∈ ball (0 : Space) (3 * R / 4),
        Ψ (σ, y) = gradSq (localRemainder U b sliceCutoff R σ) y := by
      intro σ hσ y hy
      have hyR := hsub_inner hy
      dsimp [Ψ, gradSq]
      rw [hχ.eq_one y hy, one_pow, one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      have hdiff_within : DifferentiableWithinAt ℝ
          (Function.uncurry (localRemainder U b sliceCutoff R)) S (σ, y) :=
        (hw_smooth (σ, y) ⟨hσ, hyR⟩).differentiableWithinAt (by simp)
      have hmap : MapsTo (fun z : Space => (σ, z)) (ball (0 : Space) R) S :=
        fun z hz => ⟨hσ, hz⟩
      have hinr : HasFDerivWithinAt (fun z : Space => (σ, z))
          (ContinuousLinearMap.inr ℝ ℝ Space) (ball (0 : Space) R) y :=
        ((hasFDerivAt_const σ y).prodMk (hasFDerivAt_id y)).hasFDerivWithinAt
      have hopen : HasFDerivAt (localRemainder U b sliceCutoff R σ)
          ((fderivWithin ℝ (Function.uncurry (localRemainder U b sliceCutoff R)) S (σ, y)).comp
            (ContinuousLinearMap.inr ℝ ℝ Space)) y :=
        (hdiff_within.hasFDerivWithinAt.comp y hinr hmap).hasFDerivAt (isOpen_ball.mem_nhds hyR)
      dsimp [dx]; rw [hopen.fderiv]; rfl
    have hcb_sub : closedBall (0 : Space) (3 * R / 4) ⊆ ball (0 : Space) R :=
      closedBall_subset_ball (by linarith)
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall (0 : Space) (3 * R / 4))).exists_bound_of_continuousOn
        (hΨ_cont.mono (Set.prod_mono Subset.rfl hcb_sub))
    have hcont_in : ContinuousOn
        (fun σ => ∫ y in ball (0 : Space) (3 * R / 4),
          gradSq (localRemainder U b sliceCutoff R σ) y) (Icc (-1) 0) := by
      have hc1 : ContinuousOn (fun σ => ∫ y in ball (0 : Space) (3 * R / 4), Ψ (σ, y))
          (Icc (-1) 0) := by
        refine continuousOn_of_dominated (bound := fun _ => max M 0) ?_ ?_
          (integrableOn_const (by rw [EuclideanSpace.volume_ball_fin_three]; finiteness)) ?_
        · intro σ hσ
          exact (hΨ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => ⟨hσ, hsub_inner hy⟩)).aestronglyMeasurable isOpen_ball.measurableSet
        · intro σ hσ
          refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
          exact (hM (σ, y) ⟨hσ, ball_subset_closedBall hy⟩).trans (le_max_left M 0)
        · refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy => ?_
          exact hΨ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun σ hσ => ⟨hσ, hsub_inner hy⟩)
      exact hc1.congr fun σ hσ =>
        setIntegral_congr_fun isOpen_ball.measurableSet fun y hy => (hΨ_eq σ hσ y hy).symm
    refine setIntegral_mono_on hcont_in.integrableOn_Icc hint_rhs measurableSet_Icc fun σ hσ => ?_
    have heq_σ :
        (∫ y in ball (0 : Space) (3 * R / 4), gradSq (localRemainder U b sliceCutoff R σ) y) =
        ∫ y in ball (0 : Space) (3 * R / 4),
          energyCutoff R y ^ 2 * gradSq (localRemainder U b sliceCutoff R σ) y :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun y hy => by
        rw [hχ.eq_one y hy, one_pow, one_mul]
    rw [heq_σ]
    have hint_σR : IntegrableOn
        (fun y => energyCutoff R y ^ 2 * gradSq (localRemainder U b sliceCutoff R σ) y)
        (ball (0 : Space) R) volume := by
      refine (integrable_of_continuousOn_ball_of_zero_off (isClosed_tsupport (energyCutoff R))
        hχ.tsupport_subset ?_ ?_).integrableOn
      · have h1 : ContinuousOn (fun y => Ψ (σ, y)) (ball (0 : Space) R) :=
          hΨ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => ⟨hσ, hy⟩)
        refine h1.congr fun y hy => ?_
        dsimp [Ψ, gradSq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        have hdiff_within : DifferentiableWithinAt ℝ
            (Function.uncurry (localRemainder U b sliceCutoff R)) S (σ, y) :=
          (hw_smooth (σ, y) ⟨hσ, hy⟩).differentiableWithinAt (by simp)
        have hmap : MapsTo (fun z : Space => (σ, z)) (ball (0 : Space) R) S :=
          fun z hz => ⟨hσ, hz⟩
        have hinr : HasFDerivWithinAt (fun z : Space => (σ, z))
            (ContinuousLinearMap.inr ℝ ℝ Space) (ball (0 : Space) R) y :=
          ((hasFDerivAt_const σ y).prodMk (hasFDerivAt_id y)).hasFDerivWithinAt
        have hopen : HasFDerivAt (localRemainder U b sliceCutoff R σ)
            ((fderivWithin ℝ (Function.uncurry (localRemainder U b sliceCutoff R)) S (σ, y)).comp
              (ContinuousLinearMap.inr ℝ ℝ Space)) y :=
          (hdiff_within.hasFDerivWithinAt.comp y hinr hmap).hasFDerivAt
            (isOpen_ball.mem_nhds hy)
        dsimp [dx]; rw [hopen.fderiv]; rfl
      · intro y hy; simp [image_eq_zero_of_notMem_tsupport hy]
    exact setIntegral_mono_set hint_σR
      (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (ae_of_all _ fun _ hy => hsub_inner hy)
  have hmain_s :
      energy (fun y => energyCutoff R y • localRemainder U b sliceCutoff R s y) (ball (0 : Space) R) +
        (∫ σ in Icc (-1 : ℝ) 0,
          ∫ y in ball (0 : Space) R,
            energyCutoff R y ^ 2 * gradSq (localRemainder U b sliceCutoff R σ) y) ≤
        C_tot * (1 + A) ^ 4 :=
    hmain.2.1 s hs
  linarith [hkin_inner, hdiss_inner, hmain_s]

end CriticalFlow.LocalHeat
