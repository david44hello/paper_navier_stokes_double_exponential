-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Definitions

@[expose] public section
noncomputable section

namespace CriticalFlow.PressureAnalysis

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Interval Pointwise

/-! ## Section 1: Coordinate and vector calculus identities on `Space` -/

lemma direction_apply (i j : Fin 3) :
    direction i j = if j = i then (1 : ℝ) else 0 := by
  simp [direction, EuclideanSpace.single]

lemma space_eq_sum_direction (v : Space) :
    v = ∑ i : Fin 3, v i • direction i := by
  ext j
  rw [WithLp.ofLp_sum]
  simp [direction_apply]

lemma space_sum_apply {ι : Type} (s : Finset ι) (f : ι → Space) (i : Fin 3) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  rw [WithLp.ofLp_sum]
  simp

lemma norm_direction (i : Fin 3) : ‖direction i‖ = 1 := by
  simp [direction]

lemma dx_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (y : Space) :
    dx (fun _ : Space => (0 : E)) i y = 0 := by
  change (fderiv ℝ (fun _ : Space => (0 : E)) y) (direction i) = 0
  rw [fderiv_const_apply (0 : E)]
  simp

lemma lap_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : Space) :
    lap (fun _ : Space => (0 : E)) y = 0 := by
  have h1 : ∀ i : Fin 3, dx (fun _ : Space => (0 : E)) i = fun _ => (0 : E) := by
    intro i; ext z; exact dx_zero i z
  simp [lap, h1, dx_zero]

lemma fderiv_apply_eq_sum_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (y : Space) (w : Space) :
    fderiv ℝ f y w = ∑ j : Fin 3, w j • dx f j y := by
  conv_lhs => rw [space_eq_sum_direction w]
  simp [map_sum, map_smul, dx]

lemma dx_congr_nhds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {y : Space} (h : f =ᶠ[𝓝 y] g) (i : Fin 3) :
    dx f i y = dx g i y := by
  simp only [dx, h.fderiv_eq]

lemma lap_congr_nhds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {y : Space} (h : f =ᶠ[𝓝 y] g) :
    lap f y = lap g y := by
  have hdx : ∀ i : Fin 3, dx f i =ᶠ[𝓝 y] dx g i := by
    intro i
    filter_upwards [h.eventually_nhds] with z hz
    exact dx_congr_nhds hz i
  simp only [lap]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact dx_congr_nhds (hdx i) i

lemma divV_congr_nhds {f g : Space → Space} {y : Space} (h : f =ᶠ[𝓝 y] g) :
    divV f y = divV g y := by
  simp only [divV]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_congr_nhds h i]

lemma grad_congr_nhds {p q : Space → ℝ} {y : Space} (h : p =ᶠ[𝓝 y] q) :
    grad p y = grad q y := by
  ext i
  simp [grad, dx_congr_nhds h i]

lemma clm_comp_dx {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : Space → E} {y : Space} (hf : DifferentiableAt ℝ f y) (j : Fin 3) :
    dx (fun z => L (f z)) j y = L (dx f j y) := by
  have hcomp : HasFDerivAt (fun z => L (f z)) (L.comp (fderiv ℝ f y)) y :=
    L.hasFDerivAt.comp y hf.hasFDerivAt
  rw [dx, hcomp.fderiv]
  rfl

lemma space_coord_differentiableAt {f : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (i : Fin 3) :
    DifferentiableAt ℝ (fun z => f z i) y := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : DifferentiableAt ℝ (fun z => L (f z)) y := L.differentiableAt.comp y hf
  exact hcomp

lemma fderiv_space_coord {f : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (v : Space) (i : Fin 3) :
    fderiv ℝ f y v i = fderiv ℝ (fun z => f z i) y v := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : HasFDerivAt (fun z => L (f z)) (L.comp (fderiv ℝ f y)) y :=
    L.hasFDerivAt.comp y hf.hasFDerivAt
  change L (fderiv ℝ f y v) = fderiv ℝ (fun z => L (f z)) y v
  rw [hcomp.fderiv]
  rfl

lemma dx_space_coord {f : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (j i : Fin 3) :
    dx f j y i = dx (fun z => f z i) j y :=
  fderiv_space_coord hf (direction j) i

lemma hasFDerivAt_toLp {g : Fin 3 → Space → ℝ} {g' : Fin 3 → Space →L[ℝ] ℝ} {y : Space}
    (hg : ∀ i, HasFDerivAt (g i) (g' i) y) :
    HasFDerivAt (fun z => WithLp.toLp 2 (fun i => g i z))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi g')) y :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
    y (hasFDerivAt_pi.2 hg)

lemma differentiableAt_toLp {g : Fin 3 → Space → ℝ} {y : Space}
    (hg : ∀ i, DifferentiableAt ℝ (g i) y) :
    DifferentiableAt ℝ (fun z => WithLp.toLp 2 (fun i => g i z)) y :=
  (hasFDerivAt_toLp fun i => (hg i).hasFDerivAt).differentiableAt

lemma dx_toLp {g : Fin 3 → Space → ℝ} {y : Space}
    (hg : ∀ i, DifferentiableAt ℝ (g i) y) (j : Fin 3) :
    dx (fun z => WithLp.toLp 2 (fun i => g i z)) j y =
      WithLp.toLp 2 (fun i => dx (g i) j y) := by
  have h := hasFDerivAt_toLp (fun i => (hg i).hasFDerivAt)
  ext i
  rw [dx, h.fderiv]
  rfl

lemma dx_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {y : Space} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (i : Fin 3) :
    dx (fun z => f z + g z) i y = dx f i y + dx g i y := by
  have h : HasFDerivAt (fun z => f z + g z) (fderiv ℝ f y + fderiv ℝ g y) y :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [dx, h.fderiv]
  rfl

lemma dx_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {y : Space} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (i : Fin 3) :
    dx (fun z => f z - g z) i y = dx f i y - dx g i y := by
  have h : HasFDerivAt (fun z => f z - g z) (fderiv ℝ f y - fderiv ℝ g y) y :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [dx, h.fderiv]
  rfl

lemma dx_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (i : Fin 3) (y : Space) :
    dx (fun z => -f z) i y = -dx f i y := by
  change fderiv ℝ (-f) y (direction i) = -dx f i y
  simp [dx, fderiv_neg]

lemma dx_const_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : Space → E} {y : Space} (hf : DifferentiableAt ℝ f y) (i : Fin 3) :
    dx (fun z => c • f z) i y = c • dx f i y := by
  have h : HasFDerivAt (fun z => c • f z) (c • fderiv ℝ f y) y :=
    hf.hasFDerivAt.const_smul c
  rw [dx, h.fderiv]
  rfl

lemma dx_mul {f g : Space → ℝ} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin 3) :
    dx (fun z => f z * g z) i y = dx f i y * g y + f y * dx g i y := by
  have h : HasFDerivAt (fun z => f z * g z) (f y • fderiv ℝ g y + g y • fderiv ℝ f y) y :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [dx, h.fderiv]
  change f y * dx g i y + g y * dx f i y = dx f i y * g y + f y * dx g i y
  ring

lemma dx_finset_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (s : Finset ι) {f : ι → Space → E} {y : Space}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) y) (i : Fin 3) :
    dx (fun z => ∑ k ∈ s, f k z) i y = ∑ k ∈ s, dx (f k) i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [dx_zero]
  | @insert a s ha ih =>
      have hfun : (fun z => ∑ k ∈ insert a s, f k z) =
          fun z => f a z + ∑ k ∈ s, f k z := by
        ext z
        exact Finset.sum_insert ha
      have hfa : DifferentiableAt ℝ (f a) y := hf a (Finset.mem_insert_self a s)
      have hfs : DifferentiableAt ℝ (fun z => ∑ k ∈ s, f k z) y :=
        DifferentiableAt.fun_sum fun k hk => hf k (Finset.mem_insert_of_mem hk)
      rw [hfun, dx_add hfa hfs i, ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)),
        Finset.sum_insert ha]

lemma grad_add {p q : Space → ℝ} {y : Space}
    (hp : DifferentiableAt ℝ p y) (hq : DifferentiableAt ℝ q y) :
    grad (fun z => p z + q z) y = grad p y + grad q y := by
  ext i
  simp [grad, dx_add hp hq i]

lemma grad_sub {p q : Space → ℝ} {y : Space}
    (hp : DifferentiableAt ℝ p y) (hq : DifferentiableAt ℝ q y) :
    grad (fun z => p z - q z) y = grad p y - grad q y := by
  ext i
  simp [grad, dx_sub hp hq i]

lemma divV_add {f g : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    divV (fun z => f z + g z) y = divV f y + divV g y := by
  simp [divV, dx_add hf hg, Finset.sum_add_distrib]

lemma divV_sub {f g : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    divV (fun z => f z - g z) y = divV f y - divV g y := by
  simp [divV, dx_sub hf hg, Finset.sum_sub_distrib]

lemma curl_add {f g : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    curl (fun z => f z + g z) y = curl f y + curl g y := by
  ext i
  fin_cases i <;> dsimp [curl] <;> simp [dx_add hf hg] <;> ring

lemma differentiableAt_fderiv_of_contDiffAt2 {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

lemma differentiableAt_dx_of_contDiffAt2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {y : Space} (hf : ContDiffAt ℝ 2 f y) (i : Fin 3) :
    DifferentiableAt ℝ (dx f i) y :=
  (ContinuousLinearMap.apply ℝ E (direction i)).differentiableAt.comp y
    (differentiableAt_fderiv_of_contDiffAt2 hf)

lemma lap_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {y : Space}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    lap (fun z => f z + g z) y = lap f y + lap g y := by
  have h1 : ∀ i : Fin 3,
      dx (fun z => f z + g z) i =ᶠ[𝓝 y] fun z => dx f i z + dx g i z := by
    intro i
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgz
    exact dx_add (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num)) i
  simp only [lap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_congr_nhds (h1 i) i,
    dx_add (differentiableAt_dx_of_contDiffAt2 hf i) (differentiableAt_dx_of_contDiffAt2 hg i) i]

lemma lap_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (y : Space) :
    lap (fun z => -f z) y = -lap f y := by
  have h1 : ∀ i : Fin 3, dx (fun z => -f z) i = fun z => -dx f i z := by
    intro i; ext z; exact dx_neg f i z
  simp only [lap, h1, dx_neg, Finset.sum_neg_distrib]

lemma lap_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {y : Space}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    lap (fun z => f z - g z) y = lap f y - lap g y := by
  have hsub : (fun z => f z - g z) = fun z => f z + -g z := by
    ext z; exact sub_eq_add_neg (f z) (g z)
  rw [hsub, lap_add hf hg.neg, lap_neg, ← sub_eq_add_neg]

lemma divV_grad {q : Space → ℝ} {y : Space} (hq : ContDiffAt ℝ 2 q y) :
    divV (grad q) y = lap q y := by
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (dx q i) y :=
    differentiableAt_dx_of_contDiffAt2 hq
  simp only [divV, lap]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgrad : grad q = fun z => WithLp.toLp 2 (fun k => dx q k z) := rfl
  rw [hgrad, dx_toLp hd i]

/-- Symmetry of mixed partial derivatives `dx (dx f j) i y = dx (dx f i) j y` for `C^2` maps. -/
lemma dx_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {y : Space} (hf : ContDiffAt ℝ 2 f y) (i j : Fin 3) :
    dx (dx f j) i y = dx (dx f i) j y := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y :=
    differentiableAt_fderiv_of_contDiffAt2 hf
  have hcomp : ∀ k l : Fin 3,
      dx (dx f l) k y = fderiv ℝ (fderiv ℝ f) y (direction k) (direction l) := by
    intro k l
    let L : (Space →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (direction l)
    have hL : HasFDerivAt (dx f l) (L.comp (fderiv ℝ (fderiv ℝ f) y)) y :=
      L.hasFDerivAt.comp y hdiff.hasFDerivAt
    rw [dx, hL.fderiv]
    rfl
  rw [hcomp i j, hcomp j i]
  exact (hf.isSymmSndFDerivAt (by simp)) (direction i) (direction j)

/-- The gradient of any `C^2` scalar field is curl-free. -/
lemma curl_grad_eq_zero {q : Space → ℝ} {y : Space} (hq : ContDiffAt ℝ 2 q y) :
    curl (grad q) y = 0 := by
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ (dx q k) y :=
    differentiableAt_dx_of_contDiffAt2 hq
  have hdx : ∀ i j : Fin 3, dx (grad q) i y j = dx (dx q j) i y := by
    intro i j
    have hgrad : grad q = fun z => WithLp.toLp 2 (fun k => dx q k z) := rfl
    rw [hgrad, dx_toLp hd i]
  ext k
  fin_cases k <;> dsimp [curl] <;> simp [hdx, dx_comm hq]

/-- Pointwise symmetry of Jacobian entries of a curl-free vector field on `Space`. -/
lemma dx_symm_of_curl_eq_zero {w : Space → Space} {y : Space} (hcurl : curl w y = 0)
    (i j : Fin 3) :
    dx w j y i = dx w i y j := by
  have h0 : dx w 1 y 2 - dx w 2 y 1 = 0 := by
    simpa [curl] using congrArg (fun v : Space => v 0) hcurl
  have h1 : dx w 2 y 0 - dx w 0 y 2 = 0 := by
    simpa [curl] using congrArg (fun v : Space => v 1) hcurl
  have h2 : dx w 0 y 1 - dx w 1 y 0 = 0 := by
    simpa [curl] using congrArg (fun v : Space => v 2) hcurl
  fin_cases i <;> fin_cases j <;> dsimp at * <;> linarith

lemma dx_half_norm_sq {w : Space → Space} {y : Space}
    (hw : DifferentiableAt ℝ w y) (i : Fin 3) :
    dx (fun z => ‖w z‖ ^ 2 / 2) i y = ∑ j : Fin 3, w y j * dx w i y j := by
  have hwc : ∀ j : Fin 3, DifferentiableAt ℝ (fun z => w z j) y :=
    space_coord_differentiableAt hw
  have hsq : ∀ j : Fin 3, DifferentiableAt ℝ (fun z => w z j * w z j) y := fun j => by
    change DifferentiableAt ℝ ((fun z => w z j) * (fun z => w z j)) y
    exact (hwc j).mul (hwc j)
  have hsum_diff : DifferentiableAt ℝ (fun z => ∑ j : Fin 3, w z j * w z j) y :=
    DifferentiableAt.fun_sum fun j _ => hsq j
  have h_eq : (fun z => ‖w z‖ ^ 2 / 2) =
      fun z => (1 / 2 : ℝ) • ∑ j : Fin 3, w z j * w z j := by
    ext z
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [sq, smul_eq_mul]
    ring
  rw [h_eq, dx_const_smul (1 / 2 : ℝ) hsum_diff i,
    dx_finset_sum Finset.univ (fun j _ => hsq j) i]
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dx_mul (hwc j) (hwc j) i, ← dx_space_coord hw i j]
  ring

/-- Pointwise vector curl-free identity: if `w` is differentiable at `y` and `curl w y = 0`,
then `(w · ∇) w (y) = ∇(|w|² / 2)(y)`. -/
theorem curl_eq_zero_fderiv_self {w : Space → Space} {y : Space}
    (hw : DifferentiableAt ℝ w y) (hcurl : curl w y = 0) :
    fderiv ℝ w y (w y) = grad (fun z => ‖w z‖ ^ 2 / 2) y := by
  ext i
  rw [fderiv_apply_eq_sum_dx, space_sum_apply]
  change (∑ k : Fin 3, w y k * dx w k y i) = dx (fun z => ‖w z‖ ^ 2 / 2) i y
  rw [dx_half_norm_sq hw i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dx_symm_of_curl_eq_zero hcurl i j]

/-- For a solenoidal vector field `v`, `div(v ⊗ w) = (v · ∇) w` pointwise. -/
lemma divOuter_eq_fderiv {v w : Space → Space} {y : Space}
    (hv : DifferentiableAt ℝ v y) (hw : DifferentiableAt ℝ w y) (hdiv : divV v y = 0) :
    divOuter v w y = fderiv ℝ w y (v y) := by
  have hvc : ∀ j : Fin 3, DifferentiableAt ℝ (fun z => v z j) y :=
    space_coord_differentiableAt hv
  have hwc : ∀ i : Fin 3, DifferentiableAt ℝ (fun z => w z i) y :=
    space_coord_differentiableAt hw
  ext i
  rw [fderiv_apply_eq_sum_dx, space_sum_apply]
  change (∑ j : Fin 3, dx (fun z => v z j * w z i) j y) = ∑ j : Fin 3, v y j * dx w j y i
  calc
    ∑ j : Fin 3, dx (fun z => v z j * w z i) j y
        = ∑ j : Fin 3, (dx (fun z => v z j) j y * w y i + v y j * dx (fun z => w z i) j y) := by
          refine Finset.sum_congr rfl fun j _ => dx_mul (hvc j) (hwc i) j
    _ = (∑ j : Fin 3, dx v j y j) * w y i + ∑ j : Fin 3, v y j * dx w j y i := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          · congr 1
            exact Finset.sum_congr rfl fun j _ => (dx_space_coord hv j j).symm
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [← dx_space_coord hw j i]
    _ = divV v y * w y i + ∑ j : Fin 3, v y j * dx w j y i := rfl
    _ = ∑ j : Fin 3, v y j * dx w j y i := by rw [hdiv, zero_mul, zero_add]

/-! ### Space-time smoothness and commutation of time and space derivatives -/

lemma uncurry_deriv_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {s : ℝ} {y : Space}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (s, y)) :
    deriv (fun τ => F τ y) s = fderiv ℝ (Function.uncurry F) (s, y) (1, 0) := by
  have hemb : HasDerivAt (fun τ : ℝ => (τ, y)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hcomp : HasDerivAt ((Function.uncurry F) ∘ fun τ : ℝ => (τ, y))
      (fderiv ℝ (Function.uncurry F) (s, y) (1, 0)) s :=
    hF.hasFDerivAt.comp_hasDerivAt s hemb
  change HasDerivAt (fun τ => F τ y) (fderiv ℝ (Function.uncurry F) (s, y) (1, 0)) s at hcomp
  exact hcomp.deriv

lemma uncurry_dx_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {s : ℝ} {y : Space}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (s, y)) (i : Fin 3) :
    dx (F s) i y = fderiv ℝ (Function.uncurry F) (s, y) (0, direction i) := by
  have hemb : HasFDerivAt (fun z : Space => (s, z))
      (ContinuousLinearMap.inr ℝ ℝ Space) y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  have hcomp : HasFDerivAt (F s)
      ((fderiv ℝ (Function.uncurry F) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) y :=
    hF.hasFDerivAt.comp y hemb
  rw [dx, hcomp.fderiv]
  rfl

/-- Mixed partial symmetry between `deriv` in time and `dx` in space for `C^2` space-time maps. -/
lemma deriv_dx_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {s : ℝ} {y : Space}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (s, y)) (i : Fin 3) :
    dx (fun z => deriv (fun τ => F τ z) s) i y =
      deriv (fun σ => dx (F σ) i y) s := by
  let G : ℝ × Space → E := Function.uncurry F
  have hGdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, y) :=
    differentiableAt_fderiv_of_contDiffAt2 hF
  have h1 : (fun z => deriv (fun τ => F τ z) s) =ᶠ[𝓝 y]
      fun z => (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Space))) (fderiv ℝ G (s, z)) := by
    have hev : ∀ᶠ p in 𝓝 (s, y), DifferentiableAt ℝ G p :=
      (hF.eventually (by simp)).mono fun _ hp => hp.differentiableAt (by norm_num)
    have hevy : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ G (s, z) :=
      ((continuousAt_const.prodMk continuousAt_id).tendsto).eventually hev
    filter_upwards [hevy] with z hz
    exact uncurry_deriv_eq hz
  have h2 : (fun σ => dx (F σ) i y) =ᶠ[𝓝 s]
      fun σ => (ContinuousLinearMap.apply ℝ E ((0 : ℝ), direction i)) (fderiv ℝ G (σ, y)) := by
    have hev : ∀ᶠ p in 𝓝 (s, y), DifferentiableAt ℝ G p :=
      (hF.eventually (by simp)).mono fun _ hp => hp.differentiableAt (by norm_num)
    have hevs : ∀ᶠ σ in 𝓝 s, DifferentiableAt ℝ G (σ, y) :=
      ((continuousAt_id.prodMk continuousAt_const).tendsto).eventually hev
    filter_upwards [hevs] with σ hσ
    exact uncurry_dx_eq hσ i
  rw [dx_congr_nhds h1 i, h2.deriv_eq]
  let L₁ : (ℝ × Space →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Space))
  let L₂ : (ℝ × Space →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E ((0 : ℝ), direction i)
  have hd₁ : HasFDerivAt (fun z : Space => L₁ (fderiv ℝ G (s, z)))
      (L₁.comp ((fderiv ℝ (fderiv ℝ G) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space))) y :=
    L₁.hasFDerivAt.comp y (hGdiff.hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)))
  have hemb_s : HasDerivAt (fun σ : ℝ => (σ, y)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hG_s : HasDerivAt ((fderiv ℝ G) ∘ fun σ : ℝ => (σ, y))
      (fderiv ℝ (fderiv ℝ G) (s, y) (1, 0)) s :=
    hGdiff.hasFDerivAt.comp_hasDerivAt s hemb_s
  have hd₂ : HasDerivAt (L₂ ∘ ((fderiv ℝ G) ∘ fun σ : ℝ => (σ, y)))
      (L₂ (fderiv ℝ (fderiv ℝ G) (s, y) (1, 0))) s :=
    L₂.hasFDerivAt.comp_hasDerivAt s hG_s
  change HasDerivAt (fun σ : ℝ => L₂ (fderiv ℝ G (σ, y)))
    (L₂ (fderiv ℝ (fderiv ℝ G) (s, y) (1, 0))) s at hd₂
  rw [dx, hd₁.fderiv, hd₂.deriv]
  exact (hF.isSymmSndFDerivAt (by simp)) (0, direction i) (1, 0)

lemma smooth_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hF : smooth F Ω I)
    {s : ℝ} {y : Space} (hs : s ∈ I) (hy : y ∈ Ω) :
    ContDiffAt ℝ ∞ (Function.uncurry F) (s, y) :=
  hF.contDiffAt ((hI.prod hΩ).mem_nhds ⟨hs, hy⟩)

lemma smooth_slice_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hF : smooth F Ω I)
    {s : ℝ} {y : Space} (hs : s ∈ I) (hy : y ∈ Ω) :
    ContDiffAt ℝ ∞ (F s) y :=
  (smooth_contDiffAt hΩ hI hF hs hy).comp y (contDiffAt_const.prodMk contDiffAt_id)

lemma smooth_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hF : smooth F Ω I) (i : Fin 3) :
    smooth (fun s y => dx (F s) i y) Ω I := by
  intro p hp
  have hopen : IsOpen (I ×ˢ Ω) := hI.prod hΩ
  have hFat : ContDiffAt ℝ ∞ (Function.uncurry F) p :=
    hF.contDiffAt (hopen.mem_nhds hp)
  let L : (ℝ × Space →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E ((0 : ℝ), direction i)
  have hL : ContDiffAt ℝ ∞ (fun q : ℝ × Space => L (fderiv ℝ (Function.uncurry F) q)) p :=
    L.contDiff.contDiffAt.comp p (hFat.fderiv_right (m := ∞) (by simp))
  have heq : Function.uncurry (fun s y => dx (F s) i y) =ᶠ[𝓝 p]
      fun q : ℝ × Space => L (fderiv ℝ (Function.uncurry F) q) := by
    filter_upwards [hopen.mem_nhds hp] with ⟨σ, z⟩ hσz
    exact uncurry_dx_eq ((hF.contDiffAt (hopen.mem_nhds hσz)).differentiableAt (by simp)) i
  exact (hL.congr_of_eventuallyEq heq).contDiffWithinAt

lemma smooth_grad {q : ℝ → Space → ℝ} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hq : smooth q Ω I) :
    smooth (fun s y => grad (q s) y) Ω I :=
  (contDiffOn_piLp 2).2 fun i => smooth_dx hΩ hI hq i

lemma smooth_coord {v : Velocity} {Ω : Set Space} {I : Set ℝ}
    (hv : smooth v Ω I) (i : Fin 3) :
    smooth (fun s y => v s y i) Ω I :=
  ((contDiffOn_piLp 2).1 hv) i

lemma smooth_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → Space → E} {Ω : Set Space} {I : Set ℝ}
    (hF : smooth F Ω I) (hG : smooth G Ω I) :
    smooth (fun s y => F s y - G s y) Ω I :=
  hF.sub hG

lemma smooth_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → Space → E} {Ω : Set Space} {I : Set ℝ}
    (hF : smooth F Ω I) (hG : smooth G Ω I) :
    smooth (fun s y => F s y + G s y) Ω I :=
  hF.add hG

lemma smooth_mul {f g : ℝ → Space → ℝ} {Ω : Set Space} {I : Set ℝ}
    (hf : smooth f Ω I) (hg : smooth g Ω I) :
    smooth (fun s y => f s y * g s y) Ω I :=
  hf.mul hg

lemma smooth_time_continuousAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hF : smooth F Ω I)
    {s : ℝ} {y : Space} (hs : s ∈ I) (hy : y ∈ Ω) :
    ContinuousAt (fun σ => F σ y) s :=
  (smooth_contDiffAt hΩ hI hF hs hy).continuousAt.comp (f := fun σ : ℝ => (σ,y))
    (show ContinuousAt (fun σ : ℝ => (σ,y)) s from (continuousAt_id.prodMk continuousAt_const))

lemma intervalIntegral_finset_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ι : Type} (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∑ i ∈ s, ∫ t in a..b, f i t) = ∫ t in a..b, ∑ i ∈ s, f i t := by
  exact (intervalIntegral.integral_finsetSum hf).symm

end CriticalFlow.PressureAnalysis
