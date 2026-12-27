-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Definitions
public import CriticalFlow.Claims
public import CriticalFlow.Inputs.Published

@[expose] public section
noncomputable section

namespace CriticalFlow.Short

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Pointwise

/-! # Section 6: Local initial smoothing and intervals of regularity on the inner ball -/

/-! ## 1. Vector calculus identities on three-dimensional Euclidean space -/

lemma finrank_space : Module.finrank ℝ Space = 3 := by
  simp [Space]

lemma direction_apply (i j : Fin 3) :
    direction i j = if j = i then (1 : ℝ) else 0 := by
  simp [direction]

lemma norm_direction (i : Fin 3) : ‖direction i‖ = 1 := by
  have hsq : ‖direction i‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    fin_cases i <;> simp [direction_apply]
  nlinarith [norm_nonneg (direction i)]

lemma space_eq_sum_direction (v : Space) :
    v = ∑ i : Fin 3, v i • direction i := by
  ext j
  simp [Fin.sum_univ_three, direction_apply]
  fin_cases j <;> simp

lemma fderiv_apply_eq_sum_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (x v : Space) :
    fderiv ℝ f x v = ∑ i : Fin 3, v i • dx f i x := by
  conv_lhs => rw [space_eq_sum_direction v]
  simp [map_sum, map_smul, dx]

lemma norm_coord_le (v : Space) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

lemma sq_sum_fin3_le (a : Fin 3 → ℝ) :
    (∑ i : Fin 3, a i) ^ 2 ≤ 3 * ∑ i : Fin 3, (a i) ^ 2 := by
  have h01 : 0 ≤ (a 0 - a 1) ^ 2 := sq_nonneg _
  have h12 : 0 ≤ (a 1 - a 2) ^ 2 := sq_nonneg _
  have h20 : 0 ≤ (a 2 - a 0) ^ 2 := sq_nonneg _
  simp only [Fin.sum_univ_three]
  nlinarith

lemma gradSq_nonneg (f : Space → Space) (x : Space) : 0 ≤ gradSq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_fderiv_le_sum_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (x : Space) :
    ‖fderiv ℝ f x‖ ≤ ∑ i : Fin 3, ‖dx f i x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro v
  rw [fderiv_apply_eq_sum_dx, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_coord_le v i) (norm_nonneg _)

lemma norm_fderiv_sq_le_three_mul_gradSq (f : Space → Space) (x : Space) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ 3 * gradSq f x := by
  have h1 := norm_fderiv_le_sum_dx f x
  have h2 : ‖fderiv ℝ f x‖ ^ 2 ≤ (∑ i : Fin 3, ‖dx f i x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (sq_sum_fin3_le _)

lemma norm_grad_sq (p : Space → ℝ) (x : Space) :
    ‖grad p x‖ ^ 2 = ∑ i : Fin 3, (dx p i x) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [grad]

lemma norm_grad_le_sqrt_three_fderiv (p : Space → ℝ) (x : Space) :
    ‖grad p x‖ ≤ Real.sqrt 3 * ‖fderiv ℝ p x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (grad p x)),
    ← Real.sqrt_sq (norm_nonneg (fderiv ℝ p x)), ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_grad_sq]
  have h : ∀ i : Fin 3, (dx p i x) ^ 2 ≤ ‖fderiv ℝ p x‖ ^ 2 := by
    intro i
    have hi : |dx p i x| ≤ ‖fderiv ℝ p x‖ := by
      simpa [dx, Real.norm_eq_abs, norm_direction] using
        (fderiv ℝ p x).le_opNorm (direction i)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc ∑ i : Fin 3, (dx p i x) ^ 2
      ≤ ∑ _i : Fin 3, ‖fderiv ℝ p x‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = 3 * ‖fderiv ℝ p x‖ ^ 2 := by simp

lemma curl_eq_zero_symm (f : Space → Space) (x : Space) (hc : curl f x = 0)
    (i j : Fin 3) : dx f j x i = dx f i x j := by
  have h0 : (curl f x) 0 = 0 := by simp [hc]
  have h1 : (curl f x) 1 = 0 := by simp [hc]
  have h2 : (curl f x) 2 = 0 := by simp [hc]
  simp only [curl, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
  change dx f 0 x 1 - dx f 1 x 0 = 0 at h2
  fin_cases i <;> fin_cases j <;> simp at * <;> linarith

lemma dx_coord_apply (f : Space → Space) (i j : Fin 3) (x : Space)
    (hf : DifferentiableAt ℝ f x) :
    dx (fun z => f z j) i x = dx f i x j := by
  let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  have hproj : DifferentiableAt ℝ proj (f x) := proj.differentiableAt
  change fderiv ℝ (proj ∘ f) x (direction i) = _
  rw [fderiv_comp x hproj hf, ContinuousLinearMap.fderiv]
  rfl

lemma dx_norm_sq (f : Space → Space) (i : Fin 3) (x : Space)
    (hf : DifferentiableAt ℝ f x) :
    dx (fun z => ‖f z‖ ^ 2) i x = 2 * inner ℝ (f x) (dx f i x) := by
  have h := (hf.hasFDerivAt.norm_sq).fderiv
  simp [dx, h]

/-- For a differentiable curl-free field `b`, `(b · ∇) b = ∇(|b|² / 2)`. -/
lemma curl_zero_convection_eq_grad_half_norm_sq (b : Space → Space) (x : Space)
    (hb : DifferentiableAt ℝ b x) (hc : curl b x = 0) :
    fderiv ℝ b x (b x) = grad (fun z => ‖b z‖ ^ 2 / 2) x := by
  ext i
  rw [fderiv_apply_eq_sum_dx]
  simp only [grad, PiLp.toLp_apply]
  have hdiv : HasFDerivAt (fun z => ‖b z‖ ^ 2 / 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (b x)).comp (fderiv ℝ b x))) x := by
    simpa [div_eq_inv_mul] using (hb.hasFDerivAt.norm_sq.const_mul (1 / 2 : ℝ))
  have hdx : dx (fun z => ‖b z‖ ^ 2 / 2) i x = inner ℝ (b x) (dx b i x) := by
    rw [dx, hdiv.fderiv]
    simp [dx]
  rw [hdx, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  have h0 := curl_eq_zero_symm b x hc i 0
  have h1 := curl_eq_zero_symm b x hc i 1
  have h2 := curl_eq_zero_symm b x hc i 2
  rw [h0, h1, h2]
  ring

lemma continuous_fin3_sum {X : Type*} [TopologicalSpace X] {f : Fin 3 → X → ℝ}
    (hf : ∀ i : Fin 3, Continuous (f i)) :
    Continuous (fun x => ∑ i : Fin 3, f i x) := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

lemma continuous_fin3_sum_vec {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {f : Fin 3 → X → E}
    (hf : ∀ i : Fin 3, Continuous (f i)) :
    Continuous (fun x => ∑ i : Fin 3, f i x) := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

lemma continuousOn_fin3_sum_vec {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {f : Fin 3 → X → E} {s : Set X}
    (hf : ∀ i : Fin 3, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i : Fin 3, f i x) s := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

lemma integral_fin3_sum {f : Fin 3 → Space → ℝ}
    (hf : ∀ i : Fin 3, Integrable (f i) volume) :
    (∫ x : Space, ∑ i : Fin 3, f i x) = ∑ i : Fin 3, ∫ x : Space, f i x := by
  simp_rw [Fin.sum_univ_three]
  have h01 : Integrable (fun x => f 0 x + f 1 x) volume := (hf 0).add (hf 1)
  rw [integral_add h01 (hf 2), integral_add (hf 0) (hf 1)]

/-! ## 2. Integration by parts for compactly supported fields on `Space` -/

lemma integral_deriv_eq_zero_of_hasCompactSupport {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∫ t : ℝ, deriv g t = 0 := by
  have h1 : ∫ t in Iic (0 : ℝ), deriv g t = g 0 := hsupp.integral_Iic_deriv_eq hg 0
  have h2 : ∫ t in Ioi (0 : ℝ), deriv g t = -g 0 := hsupp.integral_Ioi_deriv_eq hg 0
  have hint : Integrable (deriv g) volume :=
    (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsupp.deriv
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.2 fun _ hle hgt => not_lt_of_ge hle hgt
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
    h1, h2, add_neg_cancel]

lemma slice_insert_eq (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    WithLp.toLp 2 (i.insertNth t y) =
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + t • direction i := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, direction_apply]
  by_cases hji : j = i
  · subst hji
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
    simp [Fin.insertNth_apply_succAbove, hne]

/-- The integral over `ℝ³` of any first partial derivative of a `C¹` compactly supported
scalar function vanishes. -/
lemma integral_dx_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (i : Fin 3) : ∫ x : Space, dx f i x = 0 := by
  have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hmp2 : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm) volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  let Φ : ℝ × (Fin 2 → ℝ) ≃ᵐ Space :=
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp : MeasurePreserving Φ volume volume := hmp1.comp hmp2
  have hΦ_apply : ∀ p : ℝ × (Fin 2 → ℝ), Φ p = WithLp.toLp 2 (i.insertNth p.1 p.2) := by
    intro p
    simp [Φ]
  have hint_dx : Integrable (dx f i) volume := by
    have hcont : Continuous (dx f i) := by
      show Continuous (fun x => fderiv ℝ f x (direction i))
      exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (dx f i) := hsupp.fderiv_apply (𝕜 := ℝ) (direction i)
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [← hmp.integral_comp' (g := dx f i)]
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => dx f i (Φ p)) (volume.prod volume) := by
    change Integrable ((dx f i) ∘ Φ) volume
    exact (hmp.integrable_comp_emb Φ.measurableEmbedding).2 hint_dx
  rw [show (∫ p : ℝ × (Fin 2 → ℝ), dx f i (Φ p)) =
      ∫ y : Fin 2 → ℝ, ∫ t : ℝ, dx f i (Φ (t, y)) from integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  let x₀ : Space := WithLp.toLp 2 (i.insertNth (0 : ℝ) y)
  let γ : ℝ → Space := fun t => x₀ + t • direction i
  have hγ_smooth : ContDiff ℝ 1 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hfg : ContDiff ℝ 1 (f ∘ γ) := hf.comp hγ_smooth
  have hfg_supp : HasCompactSupport (f ∘ γ) := by
    obtain ⟨M, hM⟩ := hsupp.isCompact.isBounded.exists_norm_le
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact]
    refine Filter.mem_cocompact.2 ⟨closedBall (0 : ℝ) (M + 1), isCompact_closedBall _ _, ?_⟩
    intro t ht
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
    simp only [Function.comp_apply, Pi.zero_apply]
    by_contra hne
    have hmem : γ t ∈ tsupport f := subset_tsupport f hne
    have hle : ‖γ t‖ ≤ M := hM (γ t) hmem
    have hcoord : |t| ≤ ‖γ t‖ := by
      have hci : γ t i = t := by
        have : γ t = WithLp.toLp 2 (i.insertNth t y) := (slice_insert_eq i y t).symm
        rw [this]
        simp
      simpa [hci] using norm_coord_le (γ t) i
    linarith
  have hderiv_eq : ∀ t : ℝ, dx f i (Φ (t, y)) = deriv (f ∘ γ) t := by
    intro t
    have hγ_eq : Φ (t, y) = γ t := by
      rw [hΦ_apply]
      exact slice_insert_eq i y t
    rw [hγ_eq]
    have hdγ : HasDerivAt γ (direction i) t := by
      have h12 := (hasDerivAt_const t x₀).add ((hasDerivAt_id t).smul_const (direction i))
      rw [zero_add, one_smul] at h12
      exact h12
    have hdf : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      (hf.differentiable one_ne_zero (γ t)).hasFDerivAt
    simpa [dx] using (hdf.comp_hasDerivAt t hdγ).deriv.symm
  simp_rw [hderiv_eq]
  exact integral_deriv_eq_zero_of_hasCompactSupport hfg hfg_supp

/-- Multiply a locally `C^k` function on an open set `Ω` by a smooth compactly supported
cutoff `ψ` with `tsupport ψ ⊆ Ω` to obtain a globally `C^k` compactly supported function. -/
lemma contDiff_mul_of_tsupport_subset {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : Space → ℝ} {F : Space → E} {Ω : Set Space} {n : WithTop ℕ∞}
    (hΩ : IsOpen Ω) (hψ : ContDiff ℝ n ψ) (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ Ω) (hF : ContDiffOn ℝ n F Ω) :
    ContDiff ℝ n (fun x => ψ x • F x) ∧ HasCompactSupport (fun x => ψ x • F x) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hsupp.smul_right⟩
  by_cases hx : x ∈ Ω
  · exact (hψ.contDiffAt.smul (hF.contDiffAt (hΩ.mem_nhds hx)))
  · have hx_not : x ∉ tsupport ψ := fun h => hx (hsub h)
    have hnhds : (tsupport ψ)ᶜ ∈ 𝓝 x := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx_not
    have heq : (fun z => ψ z • F z) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hnhds] with z hz
      have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [h0]
    exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq heq

lemma integrable_cutoff_mul_on {ψ : Space → ℝ} {F : Space → ℝ} {Ω : Set Space}
    (hΩ : IsOpen Ω) (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω)
    (hF : ContinuousOn F Ω) :
    Integrable (fun x => ψ x * F x) volume := by
  have hcont : Continuous (fun x => ψ x * F x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact hψ.continuousAt.mul (hF.continuousAt (hΩ.mem_nhds hx))
    · have hnot : x ∉ tsupport ψ := fun h => hx (hsub h)
      have heq : (fun z => ψ z * F z) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      exact continuousAt_const.congr heq.symm
  have hcs : HasCompactSupport (fun x => ψ x * F x) := hsupp.mul_right
  exact hcont.integrable_of_hasCompactSupport hcs

lemma dx_mul_scalar {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dx (fun z => f z * g z) i x = dx f i x * g x + f x * dx g i x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [dx, show (fun z => f z * g z) = f * g from rfl, h]
  simp [dx]
  ring

lemma dx_inner_space {u v : Space → Space} {x : Space}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    dx (fun z => inner ℝ (u z) (v z)) i x =
      inner ℝ (dx u i x) (v x) + inner ℝ (u x) (dx v i x) := by
  have h := (hu.hasFDerivAt.inner ℝ hv.hasFDerivAt).fderiv
  simp [dx, h, add_comm]

/-- Spatial integration by parts for the pressure gradient tested against `φ² V` when `div V = 0`. -/
lemma ibp_grad_cutoff {φ P₀ : Space → ℝ} {V : Space → Space} {Ω : Set Space}
    (hΩ : IsOpen Ω) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω)
    (hP : ContDiffOn ℝ 1 P₀ Ω) (hV : ContDiffOn ℝ 1 V Ω)
    (hdiv : ∀ x ∈ Ω, divV V x = 0) :
    (∫ x : Space, inner ℝ (grad P₀ x) ((φ x) ^ 2 • V x)) =
      - ∫ x : Space, 2 * φ x * P₀ x * inner ℝ (grad φ x) (V x) := by
  let φ2 : Space → ℝ := fun x => (φ x) ^ 2
  have hφ2 : ContDiff ℝ 1 φ2 := (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).pow 2
  have hφ2_supp : HasCompactSupport φ2 := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    exact subset_tsupport φ (fun h0 => hx (by simp [φ2, h0]))
  have hφ2_sub : tsupport φ2 ⊆ Ω := by
    refine (closure_mono ?_).trans hsub
    intro x hx
    rw [Function.mem_support] at hx ⊢
    exact fun h0 => hx (by simp [φ2, h0])
  have hterm : ∀ i : Fin 3,
      (∫ x : Space, (φ x) ^ 2 * dx P₀ i x * V x i) =
        -(∫ x : Space, 2 * φ x * dx φ i x * P₀ x * V x i) -
          (∫ x : Space, (φ x) ^ 2 * P₀ x * dx V i x i) := by
    intro i
    let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    let F_loc : Space → ℝ := fun x => P₀ x * V x i
    have hF_loc : ContDiffOn ℝ 1 F_loc Ω :=
      hP.mul (proj.contDiff.comp_contDiffOn hV)
    obtain ⟨hF_cd, hF_cs⟩ :=
      contDiff_mul_of_tsupport_subset hΩ hφ2 hφ2_supp hφ2_sub hF_loc
    have hzero : ∫ x : Space, dx (fun z => φ2 z * (P₀ z * V z i)) i x = 0 :=
      integral_dx_eq_zero hF_cd hF_cs i
    have hpw : ∀ x : Space, dx (fun z => φ2 z * (P₀ z * V z i)) i x =
        2 * φ x * dx φ i x * P₀ x * V x i + (φ x) ^ 2 * dx P₀ i x * V x i +
          (φ x) ^ 2 * P₀ x * dx V i x i := by
      intro x
      by_cases hx : x ∈ Ω
      · have hdφ : DifferentiableAt ℝ φ x := (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).differentiable one_ne_zero x
        have hdφ2 : DifferentiableAt ℝ φ2 x := hdφ.pow 2
        have hdP : DifferentiableAt ℝ P₀ x :=
          (hP.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
        have hdV : DifferentiableAt ℝ V x :=
          (hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
        have hdVi : DifferentiableAt ℝ (fun z => V z i) x := proj.differentiableAt.comp x hdV
        have hdPVi : DifferentiableAt ℝ (fun z => P₀ z * V z i) x := hdP.mul hdVi
        rw [dx_mul_scalar hdφ2 hdPVi i, dx_mul_scalar hdP hdVi i,
          dx_coord_apply V i i x hdV]
        have hd_sq : dx φ2 i x = 2 * φ x * dx φ i x := by
          have : φ2 = fun z => φ z * φ z := by ext z; simp [φ2, sq]
          rw [this, dx_mul_scalar hdφ hdφ i]
          ring
        rw [hd_sq]
        simp [φ2]
        ring
      · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
        have hnhds : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have heq : (fun z => φ2 z * (P₀ z * V z i)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hnhds] with z hz
          simp [φ2, image_eq_zero_of_notMem_tsupport hz]
        simp [dx, heq.fderiv_eq, hφ0]
    have hψ1_cont : Continuous (fun x => 2 * φ x * dx φ i x) :=
      (continuous_const.mul hφ.continuous).mul
        (((hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hψ1_supp : HasCompactSupport (fun x => 2 * φ x * dx φ i x) :=
      (hsupp.mul_left).mul_right
    have hψ1_sub : tsupport (fun x => 2 * φ x * dx φ i x) ⊆ Ω := by
      refine (closure_mono ?_).trans hsub
      intro z hz; rw [Function.mem_support] at hz ⊢; exact fun h0 => hz (by simp [h0])
    have hi1 : Integrable (fun x => 2 * φ x * dx φ i x * P₀ x * V x i) volume :=
      (integrable_cutoff_mul_on hΩ hψ1_cont hψ1_supp hψ1_sub
        (hP.continuousOn.mul (proj.continuous.comp_continuousOn hV.continuousOn))).congr
        (Eventually.of_forall fun x => by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          change (2 * φ x * dx φ i x) * (P₀ x * V x i) = _
          ring)
    have hi2 : Integrable (fun x => (φ x) ^ 2 * dx P₀ i x * V x i) volume :=
      (integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
        (((hP.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mul
          (proj.continuous.comp_continuousOn hV.continuousOn))).congr
        (Eventually.of_forall fun x => by
          dsimp only [φ2, Pi.mul_apply, Function.comp_apply]
          change (φ x) ^ 2 * (dx P₀ i x * V x i) = _
          ring)
    have hi3 : Integrable (fun x => (φ x) ^ 2 * P₀ x * dx V i x i) volume :=
      (integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
        (hP.continuousOn.mul (proj.continuous.comp_continuousOn
          ((hV.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)))).congr
        (Eventually.of_forall fun x => by
          dsimp only [φ2, Pi.mul_apply, Function.comp_apply]
          change (φ x) ^ 2 * (P₀ x * dx V i x i) = _
          ring)
    have hi12 : Integrable (fun x => 2 * φ x * dx φ i x * P₀ x * V x i +
        (φ x) ^ 2 * dx P₀ i x * V x i) volume := hi1.add hi2
    simp_rw [hpw] at hzero
    rw [integral_add hi12 hi3, integral_add hi1 hi2] at hzero
    linarith
  have hlhs : (∫ x : Space, inner ℝ (grad P₀ x) ((φ x) ^ 2 • V x)) =
      ∑ i : Fin 3, ∫ x : Space, (φ x) ^ 2 * dx P₀ i x * V x i := by
    have hpw : ∀ x : Space, inner ℝ (grad P₀ x) ((φ x) ^ 2 • V x) =
        ∑ i : Fin 3, (φ x) ^ 2 * dx P₀ i x * V x i := by
      intro x
      rw [PiLp.inner_apply]
      simp only [grad, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hpw]
    refine integral_fin3_sum fun i => ?_
    let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
      (((hP.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mul
        (proj.continuous.comp_continuousOn hV.continuousOn))).congr
      (Eventually.of_forall fun x => by
        dsimp only [φ2, Pi.mul_apply, Function.comp_apply]
        change (φ x) ^ 2 * (dx P₀ i x * V x i) = _
        ring)
  rw [hlhs]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hdiv_term : (∑ i : Fin 3, ∫ x : Space, (φ x) ^ 2 * P₀ x * dx V i x i) = 0 := by
    rw [← integral_fin3_sum]
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Ω
      · simp_rw [← Finset.mul_sum]
        change (φ x) ^ 2 * P₀ x * divV V x = 0
        rw [hdiv x hx, mul_zero]
      · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    · intro i
      let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      exact (integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
        (hP.continuousOn.mul (proj.continuous.comp_continuousOn
          ((hV.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)))).congr
        (Eventually.of_forall fun x => by
          dsimp only [φ2, Pi.mul_apply, Function.comp_apply]
          change (φ x) ^ 2 * (P₀ x * dx V i x i) = _
          ring)
  rw [hdiv_term, sub_zero, ← integral_fin3_sum]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [PiLp.inner_apply]
    simp only [grad, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · intro i
    let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have hψ1_cont : Continuous (fun x => 2 * φ x * dx φ i x) :=
      (continuous_const.mul hφ.continuous).mul
        (((hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
    have hψ1_supp : HasCompactSupport (fun x => 2 * φ x * dx φ i x) :=
      (hsupp.mul_left).mul_right
    have hψ1_sub : tsupport (fun x => 2 * φ x * dx φ i x) ⊆ Ω := by
      refine (closure_mono ?_).trans hsub
      intro z hz; rw [Function.mem_support] at hz ⊢; exact fun h0 => hz (by simp [h0])
    exact (integrable_cutoff_mul_on hΩ hψ1_cont hψ1_supp hψ1_sub
      (hP.continuousOn.mul (proj.continuous.comp_continuousOn hV.continuousOn))).congr
      (Eventually.of_forall fun x => by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        change (2 * φ x * dx φ i x) * (P₀ x * V x i) = _
        ring)

/-- Spatial integration by parts for the solenoidal convection term `((U · ∇) V) · (φ² V)`
when `div U = 0`. -/
lemma ibp_convection_cutoff {φ : Space → ℝ} {U V : Space → Space} {Ω : Set Space}
    (hΩ : IsOpen Ω) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω)
    (hU : ContDiffOn ℝ 1 U Ω) (hV : ContDiffOn ℝ 1 V Ω)
    (hdiv : ∀ x ∈ Ω, divV U x = 0) :
    (∫ x : Space, inner ℝ (fderiv ℝ V x (U x)) ((φ x) ^ 2 • V x)) =
      - ∫ x : Space, φ x * inner ℝ (grad φ x) (U x) * ‖V x‖ ^ 2 := by
  let φ2 : Space → ℝ := fun x => (φ x) ^ 2
  have hφ2 : ContDiff ℝ 1 φ2 := (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).pow 2
  have hφ2_supp : HasCompactSupport φ2 := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    exact subset_tsupport φ (fun h0 => hx (by simp [φ2, h0]))
  have hφ2_sub : tsupport φ2 ⊆ Ω := by
    refine (closure_mono ?_).trans hsub
    intro x hx
    rw [Function.mem_support] at hx ⊢
    exact fun h0 => hx (by simp [φ2, h0])
  have hVsq : ContDiffOn ℝ 1 (fun x => ‖V x‖ ^ 2) Ω := by
    have : (fun x => ‖V x‖ ^ 2) = fun x => ∑ j : Fin 3, (V x j) ^ 2 := by
      ext x; rw [PiLp.norm_sq_eq_of_L2]; simp
    rw [this]
    refine ContDiffOn.sum fun j _ => ?_
    let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj j
    exact (proj.contDiff.comp_contDiffOn hV).pow 2
  have hterm : ∀ i : Fin 3,
      (∫ x : Space, (φ x) ^ 2 * (2 * inner ℝ (V x) (dx V i x)) * U x i) =
        -(∫ x : Space, 2 * φ x * dx φ i x * ‖V x‖ ^ 2 * U x i) -
          (∫ x : Space, (φ x) ^ 2 * ‖V x‖ ^ 2 * dx U i x i) := by
    intro i
    let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    let G_loc : Space → ℝ := fun x => ‖V x‖ ^ 2 * U x i
    have hG_loc : ContDiffOn ℝ 1 G_loc Ω :=
      hVsq.mul (proj.contDiff.comp_contDiffOn hU)
    obtain ⟨hG_cd, hG_cs⟩ :=
      contDiff_mul_of_tsupport_subset hΩ hφ2 hφ2_supp hφ2_sub hG_loc
    have hzero : ∫ x : Space, dx (fun z => φ2 z * (‖V z‖ ^ 2 * U z i)) i x = 0 :=
      integral_dx_eq_zero hG_cd hG_cs i
    have hpw : ∀ x : Space, dx (fun z => φ2 z * (‖V z‖ ^ 2 * U z i)) i x =
        2 * φ x * dx φ i x * ‖V x‖ ^ 2 * U x i +
          (φ x) ^ 2 * (2 * inner ℝ (V x) (dx V i x)) * U x i +
          (φ x) ^ 2 * ‖V x‖ ^ 2 * dx U i x i := by
      intro x
      by_cases hx : x ∈ Ω
      · have hdφ : DifferentiableAt ℝ φ x := (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).differentiable one_ne_zero x
        have hdφ2 : DifferentiableAt ℝ φ2 x := hdφ.pow 2
        have hdV : DifferentiableAt ℝ V x :=
          (hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
        have hdVsq : DifferentiableAt ℝ (fun z => ‖V z‖ ^ 2) x :=
          (hVsq.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
        have hdU : DifferentiableAt ℝ U x :=
          (hU.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
        have hdUi : DifferentiableAt ℝ (fun z => U z i) x := proj.differentiableAt.comp x hdU
        have hdVUi : DifferentiableAt ℝ (fun z => ‖V z‖ ^ 2 * U z i) x := hdVsq.mul hdUi
        rw [dx_mul_scalar hdφ2 hdVUi i, dx_mul_scalar hdVsq hdUi i,
          dx_norm_sq V i x hdV, dx_coord_apply U i i x hdU]
        have hd_sq : dx φ2 i x = 2 * φ x * dx φ i x := by
          have : φ2 = fun z => φ z * φ z := by ext z; simp [φ2, sq]
          rw [this, dx_mul_scalar hdφ hdφ i]
          ring
        rw [hd_sq]
        simp [φ2]
        ring
      · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
        have hnhds : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have heq : (fun z => φ2 z * (‖V z‖ ^ 2 * U z i)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hnhds] with z hz
          simp [φ2, image_eq_zero_of_notMem_tsupport hz]
        simp [dx, heq.fderiv_eq, hφ0]
    have hψ1_cont : Continuous (fun x => 2 * φ x * dx φ i x) :=
      (continuous_const.mul hφ.continuous).mul
        (((hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hψ1_supp : HasCompactSupport (fun x => 2 * φ x * dx φ i x) :=
      (hsupp.mul_left).mul_right
    have hψ1_sub : tsupport (fun x => 2 * φ x * dx φ i x) ⊆ Ω := by
      refine (closure_mono ?_).trans hsub
      intro z hz; rw [Function.mem_support] at hz ⊢; exact fun h0 => hz (by simp [h0])
    have hi1 : Integrable (fun x => 2 * φ x * dx φ i x * ‖V x‖ ^ 2 * U x i) volume :=
      (integrable_cutoff_mul_on hΩ hψ1_cont hψ1_supp hψ1_sub
        (hVsq.continuousOn.mul (proj.continuous.comp_continuousOn hU.continuousOn))).congr
        (Eventually.of_forall fun x => by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          change (2 * φ x * dx φ i x) * (‖V x‖ ^ 2 * U x i) = _
          ring)
    have hi2 : Integrable (fun x => (φ x) ^ 2 * (2 * inner ℝ (V x) (dx V i x)) * U x i) volume :=
      (integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
        ((continuousOn_const.mul (ContinuousOn.inner hV.continuousOn
          ((hV.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const))).mul
          (proj.continuous.comp_continuousOn hU.continuousOn))).congr
        (Eventually.of_forall fun x => by
          dsimp only [φ2, Pi.mul_apply, Function.comp_apply]
          change (φ x) ^ 2 * ((2 * inner ℝ (V x) (dx V i x)) * U x i) = _
          ring)
    have hi3 : Integrable (fun x => (φ x) ^ 2 * ‖V x‖ ^ 2 * dx U i x i) volume :=
      (integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
        (hVsq.continuousOn.mul (proj.continuous.comp_continuousOn
          ((hU.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)))).congr
        (Eventually.of_forall fun x => by
          dsimp only [φ2, Pi.mul_apply, Function.comp_apply]
          change (φ x) ^ 2 * (‖V x‖ ^ 2 * dx U i x i) = _
          ring)
    have hi12 : Integrable (fun x => 2 * φ x * dx φ i x * ‖V x‖ ^ 2 * U x i +
        (φ x) ^ 2 * (2 * inner ℝ (V x) (dx V i x)) * U x i) volume := hi1.add hi2
    simp_rw [hpw] at hzero
    rw [integral_add hi12 hi3, integral_add hi1 hi2] at hzero
    linarith
  have hlhs : 2 * (∫ x : Space, inner ℝ (fderiv ℝ V x (U x)) ((φ x) ^ 2 • V x)) =
      ∑ i : Fin 3, ∫ x : Space, (φ x) ^ 2 * (2 * inner ℝ (V x) (dx V i x)) * U x i := by
    rw [← integral_const_mul]
    have hpw : ∀ x : Space, 2 * inner ℝ (fderiv ℝ V x (U x)) ((φ x) ^ 2 • V x) =
        ∑ i : Fin 3, (φ x) ^ 2 * (2 * inner ℝ (V x) (dx V i x)) * U x i := by
      intro x
      rw [fderiv_apply_eq_sum_dx, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, inner_smul_right, real_inner_comm (dx V i x) (V x)]
      simp only [conj_trivial]
      ring
    simp_rw [hpw]
    refine integral_fin3_sum fun i => ?_
    let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
      ((continuousOn_const.mul (ContinuousOn.inner hV.continuousOn
        ((hV.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const))).mul
        (proj.continuous.comp_continuousOn hU.continuousOn))).congr
      (Eventually.of_forall fun x => by
        dsimp only [φ2, Pi.mul_apply, Function.comp_apply]
        change (φ x) ^ 2 * ((2 * inner ℝ (V x) (dx V i x)) * U x i) = _
        ring)
  simp_rw [hterm] at hlhs
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hlhs
  have hdiv_term : (∑ i : Fin 3, ∫ x : Space, (φ x) ^ 2 * ‖V x‖ ^ 2 * dx U i x i) = 0 := by
    rw [← integral_fin3_sum]
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Ω
      · simp_rw [← Finset.mul_sum]
        change (φ x) ^ 2 * ‖V x‖ ^ 2 * divV U x = 0
        rw [hdiv x hx, mul_zero]
      · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    · intro i
      let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      exact (integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
        (hVsq.continuousOn.mul (proj.continuous.comp_continuousOn
          ((hU.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)))).congr
        (Eventually.of_forall fun x => by
          dsimp only [φ2, Pi.mul_apply, Function.comp_apply]
          change (φ x) ^ 2 * (‖V x‖ ^ 2 * dx U i x i) = _
          ring)
  rw [hdiv_term, sub_zero] at hlhs
  have hrhs : (∑ i : Fin 3, ∫ x : Space, 2 * φ x * dx φ i x * ‖V x‖ ^ 2 * U x i) =
      2 * ∫ x : Space, φ x * inner ℝ (grad φ x) (U x) * ‖V x‖ ^ 2 := by
    rw [← integral_fin3_sum, ← integral_const_mul]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [PiLp.inner_apply]
      simp only [grad, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · intro i
      let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      have hψ1_cont : Continuous (fun x => 2 * φ x * dx φ i x) :=
        (continuous_const.mul hφ.continuous).mul
          (((hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv one_ne_zero).clm_apply
            continuous_const)
      have hψ1_supp : HasCompactSupport (fun x => 2 * φ x * dx φ i x) :=
        (hsupp.mul_left).mul_right
      have hψ1_sub : tsupport (fun x => 2 * φ x * dx φ i x) ⊆ Ω := by
        refine (closure_mono ?_).trans hsub
        intro z hz; rw [Function.mem_support] at hz ⊢; exact fun h0 => hz (by simp [h0])
      exact (integrable_cutoff_mul_on hΩ hψ1_cont hψ1_supp hψ1_sub
        (hVsq.continuousOn.mul (proj.continuous.comp_continuousOn hU.continuousOn))).congr
        (Eventually.of_forall fun x => by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          change (2 * φ x * dx φ i x) * (‖V x‖ ^ 2 * U x i) = _
          ring)
  linarith

/-- Spatial integration by parts for the Laplacian tested against `φ² V`:
`∫ ⟨ΔV, φ² V⟩ = -∫ φ² |∇V|² + (1/2) ∫ Δ(φ²) |V|²`. -/
lemma ibp_lap_cutoff {φ : Space → ℝ} {V : Space → Space} {Ω : Set Space}
    (hΩ : IsOpen Ω) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω)
    (hV : ContDiffOn ℝ 2 V Ω) :
    (∫ x : Space, inner ℝ (lap V x) ((φ x) ^ 2 • V x)) =
      -(∫ x : Space, (φ x) ^ 2 * gradSq V x) +
        (1 / 2 : ℝ) * ∫ x : Space, lap (fun z => (φ z) ^ 2) x * ‖V x‖ ^ 2 := by
  let φ2 : Space → ℝ := fun x => (φ x) ^ 2
  have hφ2_inf : ContDiff ℝ ∞ φ2 := hφ.pow 2
  have hφ2 : ContDiff ℝ 1 φ2 := hφ2_inf.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)
  have hφ2_supp : HasCompactSupport φ2 := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    exact subset_tsupport φ (fun h0 => hx (by simp [φ2, h0]))
  have hφ2_sub : tsupport φ2 ⊆ Ω := by
    refine (closure_mono ?_).trans hsub
    intro x hx
    rw [Function.mem_support] at hx ⊢
    exact fun h0 => hx (by simp [φ2, h0])
  have hV1 : ContDiffOn ℝ 1 V Ω := hV.of_le (by norm_num)
  have hVsq : ContDiffOn ℝ 1 (fun x => ‖V x‖ ^ 2) Ω := by
    have : (fun x => ‖V x‖ ^ 2) = fun x => ∑ j : Fin 3, (V x j) ^ 2 := by
      ext x; rw [PiLp.norm_sq_eq_of_L2]; simp
    rw [this]
    refine ContDiffOn.sum fun j _ => ?_
    let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj j
    exact (proj.contDiff.comp_contDiffOn hV1).pow 2
  have hterm : ∀ i : Fin 3,
      (∫ x : Space, (φ x) ^ 2 * inner ℝ (dx (dx V i) i x) (V x)) =
        -(∫ x : Space, (φ x) ^ 2 * ‖dx V i x‖ ^ 2) +
          (1 / 2 : ℝ) * ∫ x : Space, dx (dx φ2 i) i x * ‖V x‖ ^ 2 := by
    intro i
    have hdxV_cd : ContDiffOn ℝ 1 (dx V i) Ω := by
      show ContDiffOn ℝ 1 (fun x => fderiv ℝ V x (direction i)) Ω
      have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ V Ω) Ω :=
        hV.fderivWithin hΩ.uniqueDiffOn (m := 1) (by norm_num)
      refine (hfd.clm_apply (contDiffOn_const (c := direction i))).congr fun x hx => ?_
      rw [fderivWithin_of_isOpen hΩ hx]
    have hH_loc : ContDiffOn ℝ 1 (fun x => inner ℝ (V x) (dx V i x)) Ω :=
      hV1.inner ℝ hdxV_cd
    obtain ⟨hH_cd, hH_cs⟩ :=
      contDiff_mul_of_tsupport_subset hΩ hφ2 hφ2_supp hφ2_sub hH_loc
    have hzeroH : ∫ x : Space, dx (fun z => φ2 z * inner ℝ (V z) (dx V i z)) i x = 0 :=
      integral_dx_eq_zero hH_cd hH_cs i
    have hdxφ2_inf : ContDiff ℝ ∞ (dx φ2 i) := by
      show ContDiff ℝ ∞ (fun x => fderiv ℝ φ2 x (direction i))
      exact (hφ2_inf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hdxφ2_supp : HasCompactSupport (dx φ2 i) :=
      hφ2_supp.fderiv_apply (𝕜 := ℝ) (direction i)
    have hdxφ2_sub : tsupport (dx φ2 i) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (direction i)).trans hφ2_sub
    obtain ⟨hK_cd, hK_cs⟩ :=
      contDiff_mul_of_tsupport_subset hΩ (hdxφ2_inf.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)) hdxφ2_supp hdxφ2_sub hVsq
    have hzeroK : ∫ x : Space, dx (fun z => dx φ2 i z * ‖V z‖ ^ 2) i x = 0 :=
      integral_dx_eq_zero hK_cd hK_cs i
    have hpwH : ∀ x : Space, dx (fun z => φ2 z * inner ℝ (V z) (dx V i z)) i x =
        dx φ2 i x * inner ℝ (V x) (dx V i x) +
          (φ x) ^ 2 * ‖dx V i x‖ ^ 2 +
          (φ x) ^ 2 * inner ℝ (dx (dx V i) i x) (V x) := by
      intro x
      by_cases hx : x ∈ Ω
      · have hdφ2 : DifferentiableAt ℝ φ2 x := hφ2.differentiable one_ne_zero x
        have hdV : DifferentiableAt ℝ V x :=
          (hV1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
        have hddV : DifferentiableAt ℝ (dx V i) x :=
          (hdxV_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
        rw [dx_mul_scalar hdφ2 (hdV.inner ℝ hddV) i, dx_inner_space hdV hddV i,
          real_inner_self_eq_norm_sq, real_inner_comm (V x) (dx (dx V i) i x)]
        simp [φ2]
        ring
      · have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
        have hnhds : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have heq1 : (fun z => φ2 z * inner ℝ (V z) (dx V i z)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hnhds] with z hz
          simp [φ2, image_eq_zero_of_notMem_tsupport hz]
        have heq2 : φ2 =ᶠ[𝓝 x] 0 := by
          filter_upwards [hnhds] with z hz
          simp [φ2, image_eq_zero_of_notMem_tsupport hz]
        rw [dx, heq1.fderiv_eq, dx, heq2.fderiv_eq]
        simp [hφ0]
    have hpwK : ∀ x : Space, dx (fun z => dx φ2 i z * ‖V z‖ ^ 2) i x =
        dx (dx φ2 i) i x * ‖V x‖ ^ 2 + 2 * dx φ2 i x * inner ℝ (V x) (dx V i x) := by
      intro x
      by_cases hx : x ∈ Ω
      · have hddφ2 : DifferentiableAt ℝ (dx φ2 i) x :=
          (hdxφ2_inf.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).differentiable one_ne_zero x
        have hdV : DifferentiableAt ℝ V x :=
          (hV1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
        have hdVsq : DifferentiableAt ℝ (fun z => ‖V z‖ ^ 2) x :=
          (hVsq.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
        rw [dx_mul_scalar hddφ2 hdVsq i, dx_norm_sq V i x hdV]
        ring
      · have hnot : x ∉ tsupport (dx φ2 i) := fun h => hx (hdxφ2_sub h)
        have hnhds : (tsupport (dx φ2 i))ᶜ ∈ 𝓝 x :=
          (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
        have hd0 : dx φ2 i x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have heq1 : (fun z => dx φ2 i z * ‖V z‖ ^ 2) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hnhds] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
        have heq2 : dx φ2 i =ᶠ[𝓝 x] 0 := by
          filter_upwards [hnhds] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [dx, heq1.fderiv_eq, dx, heq2.fderiv_eq, hd0]
        simp
    have hiH1 : Integrable (fun x => dx φ2 i x * inner ℝ (V x) (dx V i x)) volume :=
      integrable_cutoff_mul_on hΩ hdxφ2_inf.continuous hdxφ2_supp hdxφ2_sub hH_loc.continuousOn
    have hiH2 : Integrable (fun x => (φ x) ^ 2 * ‖dx V i x‖ ^ 2) volume :=
      integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
        ((hdxV_cd.continuousOn.norm).pow 2)
    have hiH3 : Integrable (fun x => (φ x) ^ 2 * inner ℝ (dx (dx V i) i x) (V x)) volume :=
      integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
        (ContinuousOn.inner
          ((hdxV_cd.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
          hV1.continuousOn)
    have hddφ2_inf : ContDiff ℝ ∞ (dx (dx φ2 i) i) := by
      show ContDiff ℝ ∞ (fun x => fderiv ℝ (dx φ2 i) x (direction i))
      exact (hdxφ2_inf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hddφ2_supp : HasCompactSupport (dx (dx φ2 i) i) :=
      hdxφ2_supp.fderiv_apply (𝕜 := ℝ) (direction i)
    have hddφ2_sub : tsupport (dx (dx φ2 i) i) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (direction i)).trans hdxφ2_sub
    have hiK1 : Integrable (fun x => dx (dx φ2 i) i x * ‖V x‖ ^ 2) volume :=
      integrable_cutoff_mul_on hΩ hddφ2_inf.continuous hddφ2_supp hddφ2_sub hVsq.continuousOn
    have hiK2 : Integrable (fun x => 2 * dx φ2 i x * inner ℝ (V x) (dx V i x)) volume :=
      (hiH1.const_mul 2).congr (Eventually.of_forall fun x => by ring)
    have hiH12 : Integrable (fun x => dx φ2 i x * inner ℝ (V x) (dx V i x) +
        (φ x) ^ 2 * ‖dx V i x‖ ^ 2) volume := hiH1.add hiH2
    simp_rw [hpwH] at hzeroH
    rw [integral_add hiH12 hiH3, integral_add hiH1 hiH2] at hzeroH
    simp_rw [hpwK] at hzeroK
    rw [integral_add hiK1 hiK2] at hzeroK
    have hiK2_eq : (∫ x : Space, 2 * dx φ2 i x * inner ℝ (V x) (dx V i x)) =
        2 * ∫ x : Space, dx φ2 i x * inner ℝ (V x) (dx V i x) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hiK2_eq] at hzeroK
    linarith
  have hi_lhs : ∀ i : Fin 3,
      Integrable (fun x => (φ x) ^ 2 * inner ℝ (dx (dx V i) i x) (V x)) volume := by
    intro i
    have hdxV_cd : ContDiffOn ℝ 1 (dx V i) Ω := by
      show ContDiffOn ℝ 1 (fun x => fderiv ℝ V x (direction i)) Ω
      have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ V Ω) Ω :=
        hV.fderivWithin hΩ.uniqueDiffOn (m := 1) (by norm_num)
      refine (hfd.clm_apply (contDiffOn_const (c := direction i))).congr fun x hx => ?_
      rw [fderivWithin_of_isOpen hΩ hx]
    exact integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub
      (ContinuousOn.inner
        ((hdxV_cd.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
        hV1.continuousOn)
  have hi_grad : ∀ i : Fin 3, Integrable (fun x => (φ x) ^ 2 * ‖dx V i x‖ ^ 2) volume := by
    intro i
    have hdxV_cont : ContinuousOn (dx V i) Ω :=
      (hV1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
    exact integrable_cutoff_mul_on hΩ hφ2.continuous hφ2_supp hφ2_sub ((hdxV_cont.norm).pow 2)
  have hi_lapφ : ∀ i : Fin 3, Integrable (fun x => dx (dx φ2 i) i x * ‖V x‖ ^ 2) volume := by
    intro i
    have hdxφ2_inf : ContDiff ℝ ∞ (dx φ2 i) := by
      show ContDiff ℝ ∞ (fun x => fderiv ℝ φ2 x (direction i))
      exact (hφ2_inf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hdxφ2_supp : HasCompactSupport (dx φ2 i) :=
      hφ2_supp.fderiv_apply (𝕜 := ℝ) (direction i)
    have hdxφ2_sub : tsupport (dx φ2 i) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (direction i)).trans hφ2_sub
    have hddφ2_inf : ContDiff ℝ ∞ (dx (dx φ2 i) i) := by
      show ContDiff ℝ ∞ (fun x => fderiv ℝ (dx φ2 i) x (direction i))
      exact (hdxφ2_inf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hddφ2_supp : HasCompactSupport (dx (dx φ2 i) i) :=
      hdxφ2_supp.fderiv_apply (𝕜 := ℝ) (direction i)
    have hddφ2_sub : tsupport (dx (dx φ2 i) i) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (direction i)).trans hdxφ2_sub
    exact integrable_cutoff_mul_on hΩ hddφ2_inf.continuous hddφ2_supp hddφ2_sub hVsq.continuousOn
  have hlhs : (∫ x : Space, inner ℝ (lap V x) ((φ x) ^ 2 • V x)) =
      ∑ i : Fin 3, ∫ x : Space, (φ x) ^ 2 * inner ℝ (dx (dx V i) i x) (V x) := by
    have hpw : ∀ x : Space, inner ℝ (lap V x) ((φ x) ^ 2 • V x) =
        ∑ i : Fin 3, (φ x) ^ 2 * inner ℝ (dx (dx V i) i x) (V x) := by
      intro x
      simp only [lap]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right]
    simp_rw [hpw]
    exact integral_fin3_sum hi_lhs
  rw [hlhs]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← integral_fin3_sum hi_grad, ← integral_fin3_sum hi_lapφ]
  congr 1
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    simp [gradSq, Finset.mul_sum]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    simp [lap, φ2, Finset.sum_mul]

/-- 3D Gagliardo–Nirenberg–Sobolev inequality on `Space` from Mathlib, bounding the `L⁶` norm
of any `C¹` compactly supported vector field by a universal multiple of the `L²` norm of its
spatial gradient. -/
lemma exists_gns_space_const :
    ∃ C_gns : ℝ, 0 < C_gns ∧ ∀ (g : Space → Space),
      ContDiff ℝ 1 g → HasCompactSupport g →
      MemLp g 6 volume ∧
      (eLpNorm g 6 volume).toReal ≤
        C_gns * Real.sqrt (∫ x : Space, gradSq g x) := by
  let C₀ : ℝ≥0 := MeasureTheory.SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  refine ⟨(C₀ : ℝ) * Real.sqrt 3 + 1, by positivity, ?_⟩
  intro g hg hsupp
  have hmem_g : MemLp g 6 volume :=
    hg.continuous.memLp_of_hasCompactSupport hsupp
  refine ⟨hmem_g, ?_⟩
  have hgns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure Space))
    (p := 2) (p' := 6) hg hsupp (by norm_num) (by rw [finrank_space]; norm_num)
    (by rw [finrank_space]; norm_num)
  have hcont_grad : Continuous (fun x => gradSq g x) := by
    refine continuous_fin3_sum fun i => ?_
    exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2)
  have hcs_grad : HasCompactSupport (fun x => gradSq g x) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have heq : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hgs0 : gradSq g x = 0 := by
      simp [gradSq, dx, heq.fderiv_eq]
    exact hx hgs0
  have hint_grad : Integrable (fun x => gradSq g x) volume :=
    hcont_grad.integrable_of_hasCompactSupport hcs_grad
  have hcont_fd : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hcs_fd : HasCompactSupport (fderiv ℝ g) := hsupp.fderiv (𝕜 := ℝ)
  have hmem_fd : MemLp (fderiv ℝ g) 2 volume :=
    hcont_fd.memLp_of_hasCompactSupport hcs_fd
  have hfd_le : (eLpNorm (fderiv ℝ g) 2 volume).toReal ≤
      Real.sqrt 3 * Real.sqrt (∫ x : Space, gradSq g x) := by
    have hsq : (eLpNorm (fderiv ℝ g) 2 volume).toReal ^ 2 ≤
        3 * (∫ x : Space, gradSq g x) := by
      rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hmem_fd]
      rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num]
      have hnn : 0 ≤ ∫ x : Space, ‖fderiv ℝ g x‖ ^ (2 : ℝ) :=
        integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
      norm_num
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (hint_grad.const_mul 3) (Eventually.of_forall fun x => ?_)
      simpa using norm_fderiv_sq_le_three_mul_gradSq g x
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt hsq
  have hfin : (C₀ : ℝ≥0∞) * eLpNorm (fderiv ℝ g) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hmem_fd.eLpNorm_ne_top
  have h1 : (eLpNorm g 6 volume).toReal ≤
      (C₀ : ℝ) * (eLpNorm (fderiv ℝ g) 2 volume).toReal := by
    have := (ENNReal.toReal_le_toReal hmem_g.eLpNorm_ne_top hfin).2 hgns
    simpa [ENNReal.toReal_mul] using this
  have hsqrt_nn : 0 ≤ Real.sqrt (∫ x : Space, gradSq g x) := Real.sqrt_nonneg _
  calc (eLpNorm g 6 volume).toReal
      ≤ (C₀ : ℝ) * (Real.sqrt 3 * Real.sqrt (∫ x : Space, gradSq g x)) :=
        h1.trans (mul_le_mul_of_nonneg_left hfd_le C₀.coe_nonneg)
    _ ≤ ((C₀ : ℝ) * Real.sqrt 3 + 1) * Real.sqrt (∫ x : Space, gradSq g x) := by
        nlinarith

/-! ## 3. Scaled smooth spatial cutoff bumps with uniform derivative bounds -/

def unitBump : ContDiffBump (0 : Space) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩

def localCutoff (y : Space) (l : ℝ) (x : Space) : ℝ :=
  unitBump (l⁻¹ • (x - y))

lemma unitBump_contDiff : ContDiff ℝ ∞ (unitBump : Space → ℝ) :=
  unitBump.contDiff

lemma unitBump_hasCompactSupport : HasCompactSupport (unitBump : Space → ℝ) :=
  unitBump.hasCompactSupport

lemma localCutoff_nonneg (y : Space) (l : ℝ) (x : Space) : 0 ≤ localCutoff y l x :=
  unitBump.nonneg

lemma localCutoff_le_one (y : Space) (l : ℝ) (x : Space) : localCutoff y l x ≤ 1 :=
  unitBump.le_one

lemma localCutoff_eq_one {y : Space} {l : ℝ} (hl : 0 < l) {x : Space}
    (hx : x ∈ closedBall y l) : localCutoff y l x = 1 := by
  apply unitBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl]
  rw [mem_closedBall, dist_eq_norm] at hx
  change l⁻¹ * ‖x - y‖ ≤ 1
  rwa [inv_mul_le_iff₀ hl, mul_one]

lemma localCutoff_tsupport_subset {y : Space} {l : ℝ} (hl : 0 < l) :
    tsupport (localCutoff y l) ⊆ ball y (2 * l) := by
  intro x hx
  have hsub : Function.support (localCutoff y l) ⊆ ball y (3 * l / 2) := by
    intro z hz
    rw [Function.mem_support] at hz
    have hzb : l⁻¹ • (z - y) ∈ Function.support (unitBump : Space → ℝ) := hz
    rw [unitBump.support_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hl] at hzb
    change l⁻¹ * ‖z - y‖ < 3 / 2 at hzb
    rw [mem_ball, dist_eq_norm]
    linarith [(inv_mul_lt_iff₀ hl).1 hzb]
  have hcl : tsupport (localCutoff y l) ⊆ closedBall y (3 * l / 2) := by
    calc tsupport (localCutoff y l)
        = closure (Function.support (localCutoff y l)) := rfl
      _ ⊆ closure (ball y (3 * l / 2)) := closure_mono hsub
      _ ⊆ closedBall y (3 * l / 2) := closure_ball_subset_closedBall
  have hxc := hcl hx
  rw [mem_closedBall] at hxc
  rw [mem_ball]
  linarith

lemma localCutoff_hasCompactSupport {y : Space} {l : ℝ} (hl : 0 < l) :
    HasCompactSupport (localCutoff y l) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (2 * l))
    ((subset_tsupport _).trans ((localCutoff_tsupport_subset hl).trans ball_subset_closedBall))

lemma localCutoff_contDiff (y : Space) (l : ℝ) :
    ContDiff ℝ ∞ (localCutoff y l) :=
  unitBump_contDiff.comp ((contDiff_id.sub (contDiff_const (c := y))).const_smul l⁻¹)

/-- Universal bounds for the gradient of `localCutoff y l` and the Laplacian of its square. -/
lemma exists_localCutoff_bounds :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (y : Space) (l : ℝ), 0 < l → ∀ x : Space,
      ‖grad (localCutoff y l) x‖ ≤ C₁ / l ∧
      |lap (fun z => (localCutoff y l z) ^ 2) x| ≤ C₂ / l ^ 2 := by
  let ψ : Space → ℝ := unitBump
  let ψ2 : Space → ℝ := fun z => (ψ z) ^ 2
  have hψ : ContDiff ℝ ∞ ψ := unitBump_contDiff
  have hψ2 : ContDiff ℝ ∞ ψ2 := hψ.pow 2
  have hcs1 : HasCompactSupport (fun z => ‖grad ψ z‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnot
    have hout : z ∈ (closedBall (0 : Space) (3 / 2))ᶜ := by
      intro hmem
      apply hnot
      rw [mem_closedBall] at hmem ⊢
      linarith
    have heq : ψ =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hout] with w hw
      have hw' : w ∉ tsupport ψ := by
        rw [unitBump.tsupport_eq]
        exact hw
      exact image_eq_zero_of_notMem_tsupport hw'
    have hgrad0 : grad ψ z = 0 := by
      ext i
      simp [grad, dx, heq.fderiv_eq]
    exact hz (by simp [hgrad0])
  have hcont1 : Continuous (fun z => ‖grad ψ z‖) := by
    have hsq_cont : Continuous (fun z => ‖grad ψ z‖ ^ 2) := by
      simp_rw [norm_grad_sq]
      refine continuous_fin3_sum fun i => ?_
      exact (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
    have heq : (fun z => ‖grad ψ z‖) = fun z => Real.sqrt (‖grad ψ z‖ ^ 2) := by
      ext z
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact Real.continuous_sqrt.comp hsq_cont
  obtain ⟨z₁, hz₁⟩ := hcont1.exists_forall_ge_of_hasCompactSupport hcs1
  have hcs2 : HasCompactSupport (fun z => |lap ψ2 z|) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnot
    have hout : z ∈ (closedBall (0 : Space) (3 / 2))ᶜ := by
      intro hmem
      apply hnot
      rw [mem_closedBall] at hmem ⊢
      linarith
    have heq : ψ2 =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hout] with w hw
      have hw' : w ∉ tsupport ψ := by
        rw [unitBump.tsupport_eq]
        exact hw
      simp [ψ2, ψ, image_eq_zero_of_notMem_tsupport hw']
    have hlap0 : lap ψ2 z = 0 := by
      have hdx_zero : ∀ i : Fin 3, dx ψ2 i =ᶠ[𝓝 z] 0 := by
        intro i
        filter_upwards [heq.fderiv (𝕜 := ℝ)] with w hw
        simp [dx, hw]
      simp only [lap]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [dx, (hdx_zero i).fderiv_eq]
    exact hz (by simp [hlap0])
  have hcont2 : Continuous (fun z => |lap ψ2 z|) := by
    refine continuous_abs.comp (continuous_fin3_sum fun i => ?_)
    have hdi : ContDiff ℝ ∞ (dx ψ2 i) := by
      show ContDiff ℝ ∞ (fun x => fderiv ℝ ψ2 x (direction i))
      exact (hψ2.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hddi : Continuous (dx (dx ψ2 i) i) := by
      show Continuous (fun x => fderiv ℝ (dx ψ2 i) x (direction i))
      exact (hdi.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hddi
  obtain ⟨z₂, hz₂⟩ := hcont2.exists_forall_ge_of_hasCompactSupport hcs2
  refine ⟨‖grad ψ z₁‖ + 1, |lap ψ2 z₂| + 1, by positivity, by positivity, ?_⟩
  intro y l hl x
  let A_map : Space → Space := fun w => l⁻¹ • (w - y)
  have hA_smooth : ContDiff ℝ ∞ A_map :=
    (contDiff_id.sub (contDiff_const (c := y))).const_smul l⁻¹
  have hA_fderiv : ∀ w, HasFDerivAt A_map (l⁻¹ • ContinuousLinearMap.id ℝ Space) w := by
    intro w
    have h1 : HasFDerivAt (fun u : Space => u - y) (ContinuousLinearMap.id ℝ Space) w := by
      simpa using (hasFDerivAt_id w).sub_const y
    convert h1.const_smul l⁻¹ using 1
  have hdx_scale : ∀ (g : Space → ℝ), ContDiff ℝ ∞ g → ∀ i w,
      dx (fun u => g (A_map u)) i w = l⁻¹ * dx g i (A_map w) := by
    intro g hg i w
    have hcomp : HasFDerivAt (fun u => g (A_map u))
        ((fderiv ℝ g (A_map w)).comp (l⁻¹ • ContinuousLinearMap.id ℝ Space)) w :=
      (hg.differentiable (by simp) (A_map w)).hasFDerivAt.comp w (hA_fderiv w)
    simp [dx, hcomp.fderiv]
  constructor
  · have hgrad_eq : ‖grad (localCutoff y l) x‖ = l⁻¹ * ‖grad ψ (A_map x)‖ := by
      have hsq : ‖grad (localCutoff y l) x‖ ^ 2 = (l⁻¹ * ‖grad ψ (A_map x)‖) ^ 2 := by
        rw [norm_grad_sq, mul_pow, norm_grad_sq]
        have : ∀ i : Fin 3, (dx (localCutoff y l) i x) ^ 2 =
            (l⁻¹) ^ 2 * (dx ψ i (A_map x)) ^ 2 := by
          intro i
          change (dx (fun u => ψ (A_map u)) i x) ^ 2 = _
          rw [hdx_scale ψ hψ i x]
          ring
        simp_rw [this, ← Finset.mul_sum]
      have hnn : 0 ≤ l⁻¹ * ‖grad ψ (A_map x)‖ := mul_nonneg (inv_nonneg.2 hl.le) (norm_nonneg _)
      nlinarith [sq_nonneg (‖grad (localCutoff y l) x‖ - l⁻¹ * ‖grad ψ (A_map x)‖),
        norm_nonneg (grad (localCutoff y l) x)]
    rw [hgrad_eq, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hl.le)
    linarith [hz₁ (A_map x)]
  · have hlap_eq : lap (fun z => (localCutoff y l z) ^ 2) x = (l⁻¹) ^ 2 * lap ψ2 (A_map x) := by
      simp only [lap]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : dx (fun z => (localCutoff y l z) ^ 2) i =
          fun w => l⁻¹ * dx ψ2 i (A_map w) := by
        ext w
        exact hdx_scale ψ2 hψ2 i w
      have hdi : ContDiff ℝ ∞ (dx ψ2 i) := by
        show ContDiff ℝ ∞ (fun w => fderiv ℝ ψ2 w (direction i))
        exact (hψ2.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      rw [h1]
      have hsmul : dx (fun w => l⁻¹ * dx ψ2 i (A_map w)) i x =
          l⁻¹ * dx (fun w => dx ψ2 i (A_map w)) i x := by
        have hd : DifferentiableAt ℝ (fun w => dx ψ2 i (A_map w)) x :=
          (hdi.comp hA_smooth).differentiable (by simp) x
        have hcm := (hd.hasFDerivAt.const_mul l⁻¹).fderiv
        rw [dx, hcm]
        simp [dx]
      rw [hsmul, hdx_scale (dx ψ2 i) hdi i x]
      ring
    rw [hlap_eq, abs_mul, abs_pow, abs_inv, abs_of_pos hl, div_eq_mul_inv, inv_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (pow_nonneg hl.le 2))
    linarith [hz₂ (A_map x)]

/-! ## 4. Double Riesz transform kernel and standard Calderón–Zygmund properties -/

lemma abs_doubleRieszKernel_le (i j : Fin 3) {w : Space} (hw : w ≠ 0) :
    |doubleRieszKernel i j w| ≤ 1 / (Real.pi * ‖w‖ ^ 3) := by
  have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnum : |3 * w i * w j - if i = j then ‖w‖ ^ 2 else 0| ≤ 4 * ‖w‖ ^ 2 := by
    have hi : |w i| ≤ ‖w‖ := norm_coord_le w i
    have hj : |w j| ≤ ‖w‖ := norm_coord_le w j
    have hij : |w i * w j| ≤ ‖w‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hi hj (abs_nonneg _) hnorm.le
    have h1 : |3 * w i * w j| ≤ 3 * ‖w‖ ^ 2 := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact mul_le_mul_of_nonneg_left hij (by norm_num)
    have h2 : |if i = j then ‖w‖ ^ 2 else 0| ≤ ‖w‖ ^ 2 := by
      split_ifs <;> simp [abs_of_nonneg (sq_nonneg ‖w‖)]
    calc |3 * w i * w j - if i = j then ‖w‖ ^ 2 else 0|
        ≤ |3 * w i * w j| + |if i = j then ‖w‖ ^ 2 else 0| := abs_sub _ _
      _ ≤ 3 * ‖w‖ ^ 2 + ‖w‖ ^ 2 := add_le_add h1 h2
      _ = 4 * ‖w‖ ^ 2 := by ring
  rw [doubleRieszKernel, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi * ‖w‖ ^ 5)]
  calc |3 * w i * w j - if i = j then ‖w‖ ^ 2 else 0| / (4 * Real.pi * ‖w‖ ^ 5)
      ≤ (4 * ‖w‖ ^ 2) / (4 * Real.pi * ‖w‖ ^ 5) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * ‖w‖ ^ 3) := by
        field_simp [hpi.ne', hnorm.ne']

/-- Radial `L³(ℝ³)` integral bound for `‖w‖⁻³` outside `ball 0 r₀`:
`∫_{‖w‖ ≥ r₀} ‖w‖⁻⁹ dw = (2π / 3) r₀⁻⁶`. -/
lemma radial_inv_norm_pow_nine_integral {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Integrable (fun w : Space => (Ici r₀).indicator (fun r : ℝ => r ^ (-9 : ℝ)) ‖w‖) volume ∧
    (∫ w : Space, (Ici r₀).indicator (fun r : ℝ => r ^ (-9 : ℝ)) ‖w‖) =
      (2 * Real.pi / 3) * r₀ ^ (-6 : ℝ) := by
  let g : ℝ → ℝ := (Ici r₀).indicator (fun r : ℝ => r ^ (-9 : ℝ))
  have hg_int_on : IntegrableOn (fun y : ℝ => y ^ (3 - 1) • g y) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun y : ℝ => y ^ (-7 : ℝ)) (Ioi r₀) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-7 : ℝ) < -1) hr₀
    have h2 : IntegrableOn (fun y : ℝ => (Ici r₀).indicator (fun r : ℝ => r ^ (-7 : ℝ)) y)
        (Ioi 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have heq : (Ioi (0 : ℝ)).indicator ((Ici r₀).indicator (fun r : ℝ => r ^ (-7 : ℝ)))
          =ᵐ[volume] (Ioi r₀).indicator (fun r : ℝ => r ^ (-7 : ℝ)) := by
        have hae : ({r₀} : Set ℝ)ᶜ ∈ ae volume := by simp [compl_mem_ae_iff]
        filter_upwards [hae] with y hy
        simp only [mem_compl_iff, mem_singleton_iff] at hy
        by_cases h : r₀ < y
        · have h0 : 0 < y := hr₀.trans h
          simp [indicator_of_mem, h, h.le, h0]
        · have hle : ¬ r₀ ≤ y := fun h' => hy (le_antisymm h' (not_lt.1 h)).symm
          simp [indicator_of_notMem, h, hle]
      rw [integrable_congr heq, integrable_indicator_iff measurableSet_Ioi]
      exact h1
    refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at hy
    simp only [g, smul_eq_mul]
    by_cases hry : r₀ ≤ y
    · simp only [indicator_of_mem, mem_Ici, hry]
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]
      norm_num
    · simp [indicator_of_notMem, hry]
  have hint : Integrable (fun w : Space => g ‖w‖) volume := by
    rw [MeasureTheory.integrable_fun_norm_addHaar volume, finrank_space]
    exact hg_int_on
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.integral_fun_norm_addHaar volume g, finrank_space]
  have hvol1 : volume.real (ball (0 : Space) 1) = 4 * Real.pi / 3 := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  have h1d : (∫ y in Ioi (0 : ℝ), y ^ 2 • g y) = r₀ ^ (-6 : ℝ) / 6 := by
    have hae : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
        y ^ 2 • g y = (Ioi r₀).indicator (fun r : ℝ => r ^ (-7 : ℝ)) y := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have hne : ({r₀} : Set ℝ)ᶜ ∈ ae volume := by simp [compl_mem_ae_iff]
      filter_upwards [hne] with y hy hy0
      simp only [mem_compl_iff, mem_singleton_iff] at hy
      simp only [mem_Ioi] at hy0
      simp only [g, smul_eq_mul]
      by_cases h : r₀ < y
      · simp only [indicator_of_mem, mem_Ici, h.le, mem_Ioi, h]
        rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy0]
        norm_num
      · have hle : ¬ r₀ ≤ y := fun h' => hy (le_antisymm h' (not_lt.1 h)).symm
        simp [indicator_of_notMem, h, hle]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi hr₀.le),
      integral_Ioi_rpow_of_lt (by norm_num : (-7 : ℝ) < -1) hr₀]
    ring_nf
  rw [hvol1, h1d]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

/-! ## 5. Rescaled local smooth configuration (6.1)–(6.4) and perturbed CKN criterion (6.3) -/

/-- Joint space-time smoothness on `Icc a b ×ˢ Ω` (`IsOpen Ω`, `a < b`) is preserved by spatial
directional differentiation `dx · i`. -/
lemma smooth_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {Ω : Set Space} {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ω)
    (hF : smooth F Ω (Icc a b)) (i : Fin 3) :
    smooth (fun t x => dx (F t) i x) Ω (Icc a b) := by
  let S : Set (ℝ × Space) := Icc a b ×ˢ Ω
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod hΩ.uniqueDiffOn
  have hfd : ContDiffOn ℝ ∞ (fun p : ℝ × Space =>
      fderivWithin ℝ (Function.uncurry F) S p (0, direction i)) S :=
    (hF.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const
  refine hfd.congr fun p hp => ?_
  rcases p with ⟨t, x⟩
  rcases hp with ⟨ht, hx⟩
  let ι : Space → ℝ × Space := fun z => (t, z)
  have hι : HasFDerivWithinAt ι (ContinuousLinearMap.inr ℝ ℝ Space) Ω x :=
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
  have hmaps : MapsTo ι Ω S := fun z hz => ⟨ht, hz⟩
  have hF_at : DifferentiableWithinAt ℝ (Function.uncurry F) S (t, x) :=
    (hF.contDiffWithinAt ⟨ht, hx⟩).differentiableWithinAt (by simp)
  have hcomp : HasFDerivWithinAt (F t)
      ((fderivWithin ℝ (Function.uncurry F) S (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ Space)) Ω x :=
    hF_at.hasFDerivWithinAt.comp x hι hmaps
  have hopen : HasFDerivAt (F t)
      ((fderivWithin ℝ (Function.uncurry F) S (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    hcomp.hasFDerivAt (hΩ.mem_nhds hx)
  simp [Function.uncurry, dx, hopen.fderiv]

lemma smooth_slice_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {Ω : Set Space} {I : Set ℝ} {t : ℝ}
    (hF : smooth F Ω I) (ht : t ∈ I) :
    ContDiffOn ℝ ∞ (F t) Ω := by
  have hι : ContDiffOn ℝ ∞ (fun x : Space => (t, x)) Ω :=
    contDiffOn_const.prodMk contDiffOn_id
  exact hF.comp hι (fun x hx => ⟨ht, hx⟩)

/-- Internal hypotheses (6.1)–(6.4) of Section 6 for the
rescaled local smooth velocity `U`, pressure `P`, double Riesz pressure `P₀`, harmonic pressure
gradient primitive `b`, corrected velocity `V = U + b`, solenoidal heat evolution `e`, remainder
`w = V - e`, and outer spatial cutoff `χ`. -/
structure LocalRescaledSetup
    (T : Fin 3 → Fin 3 → (Space → ℝ) → (Space → ℝ))
    (C_b C_e C_χ C_en A R : ℝ)
    (U : Velocity) (P P₀ : Pressure) (b V e w : Velocity) (χ : Space → ℝ) : Prop where
  riesz : IsDoubleRieszTransform T
  hA : 2 ≤ A
  hR100 : 100 ≤ R
  hRA : A ≤ R
  hCb_pos : 0 < C_b
  hCe_pos : 0 < C_e
  hCχ_pos : 0 < C_χ
  hCen_pos : 0 < C_en
  /-- Rescaled smooth Navier–Stokes solution on `B_{2R} × [-1, 0]`. -/
  sol : Solution U P (ball 0 (2 * R)) (Icc (-1) 0)
  /-- Critical `L^∞_t L³_x(B_{2R} × [-1, 0]) ≤ A` bound. -/
  crit : critical U (ball 0 (2 * R)) (Icc (-1) 0) A
  /-- Smoothness of the double Riesz pressure `P₀` on `B_{2R} × [-1, 0]`. -/
  P₀_smooth : smooth P₀ (ball 0 (2 * R)) (Icc (-1) 0)
  /-- Representation of `P₀` as the double Riesz transform of `(U ⊗ U) 1_{B_{2R}}`. -/
  P₀_riesz : ∀ t ∈ Icc (-1) 0, ∀ᵐ x ∂volume,
    P₀ t x = ∑ i : Fin 3, ∑ j : Fin 3,
      T i j ((ball 0 (2 * R)).indicator (fun z => U t z i * U t z j)) x
  /-- Smoothness, solenoidality, and curl-freeness of the harmonic drift primitive `b`. -/
  b_smooth : smooth b (ball 0 (2 * R)) (Icc (-1) 0)
  b_solenoidal : ∀ t ∈ Icc (-1) 0, ∀ x ∈ ball 0 R, divV (b t) x = 0
  b_curl_free : ∀ t ∈ Icc (-1) 0, ∀ x ∈ ball 0 R, curl (b t) x = 0
  /-- Corrected velocity `V = U + b`. -/
  V_def : ∀ t x, V t x = U t x + b t x
  /-- Estimate (6.1) (`eq:local-harm`): `‖b‖_∞ + R ‖∇b‖_∞ ≤ C_b (A / R + A² / R³)` on `B_R`. -/
  harm_bound : ∀ t ∈ Icc (-1) 0, ∀ x ∈ ball 0 R,
    ‖b t x‖ + R * ‖fderiv ℝ (b t) x‖ ≤ C_b * (A / R + A ^ 2 / R ^ 3)
  /-- Corrected local evolution equation (6.2) (`eq:local-corrected`) on `B_R × (-1, 0)`. -/
  corrected_eq : ∀ t ∈ Ioo (-1) 0, ∀ x ∈ ball 0 R,
    deriv (fun s => V s x) t - lap (V t) x = -fderiv ℝ (U t) x (U t x) - grad (P₀ t) x
  /-- Free heat extension `e` of `U(-1)` with solenoidal `L³` and `L⁶` heat bounds. -/
  e_smooth : smooth e (ball 0 (2 * R)) (Ioc (-1) 0)
  e_L3 : ∀ t ∈ Icc (-1) 0,
    MemLp (e t) 3 (volume.restrict (ball 0 R)) ∧
    (eLpNorm (e t) 3 (volume.restrict (ball 0 R))).toReal ≤ C_e * A
  e_L6 : ∀ t ∈ Ioc (-1) 0,
    MemLp (e t) 6 (volume.restrict (ball 0 R)) ∧
    (eLpNorm (e t) 6 (volume.restrict (ball 0 R))).toReal ≤
      C_e * A * (1 + t) ^ (-(1 / 4 : ℝ))
  /-- Remainder `w = V - e` on `B_R × [-1, 0]`. -/
  w_def : ∀ t ∈ Icc (-1) 0, ∀ x ∈ ball 0 R, w t x = V t x - e t x
  /-- Smooth spatial cutoff `χ` supported in `B_R` and equal to `1` on `B_{3R/4}`. -/
  χ_smooth : ContDiff ℝ ∞ χ
  χ_supp : tsupport χ ⊆ ball 0 R
  χ_one : ∀ x ∈ ball 0 (3 * R / 4), χ x = 1
  χ_bounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  χ_grad : ∀ x, ‖grad χ x‖ ≤ C_χ / R
  /-- Ball-size-independent energy inequality (6.4) (`eq:local-energy`). -/
  local_energy :
    (∀ s ∈ Icc (-1) 0, (∫ x : Space, ‖χ x • w s x‖ ^ 2) ≤ C_en * (1 + A) ^ 4) ∧
    IntegrableOn (fun s => ∫ x : Space, (χ x) ^ 2 * gradSq (w s) x) (Icc (-1) 0) volume ∧
    (∫ s in Icc (-1) 0, ∫ x : Space, (χ x) ^ 2 * gradSq (w s) x) ≤ C_en * (1 + A) ^ 4

section BasicSetupBounds

variable {T : Fin 3 → Fin 3 → (Space → ℝ) → (Space → ℝ)}
variable {C_b C_e C_χ C_en A R : ℝ}
variable {U : Velocity} {P P₀ : Pressure} {b V e w : Velocity} {χ : Space → ℝ}

lemma LocalRescaledSetup.V_smooth
    (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ) :
    smooth V (ball 0 (2 * R)) (Icc (-1) 0) := by
  have heq : Function.uncurry V = Function.uncurry U + Function.uncurry b := by
    ext ⟨t, x⟩ j; simp [Function.uncurry, H.V_def t x]
  rw [smooth, heq]
  exact H.sol.velocity.add H.b_smooth

lemma LocalRescaledSetup.V_solenoidal
    (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ)
    {t : ℝ} (ht : t ∈ Icc (-1) 0) {x : Space} (hx : x ∈ ball 0 R) :
    divV (V t) x = 0 := by
  have hR : R > 0 := by linarith [H.hR100]
  have hx2 : x ∈ ball 0 (2 * R) := ball_subset_ball (by linarith) hx
  have hdU : DifferentiableAt ℝ (U t) x :=
    ((smooth_slice_contDiffOn H.sol.velocity ht).contDiffAt
      (isOpen_ball.mem_nhds hx2)).differentiableAt (by simp)
  have hdb : DifferentiableAt ℝ (b t) x :=
    ((smooth_slice_contDiffOn H.b_smooth ht).contDiffAt
      (isOpen_ball.mem_nhds hx2)).differentiableAt (by simp)
  have hfun : V t = U t + b t := by ext z j; simp [H.V_def t z]
  have hdiv : divV (V t) x = divV (U t) x + divV (b t) x := by
    simp only [divV, hfun, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfd := (hdU.hasFDerivAt.add hdb.hasFDerivAt).fderiv
    change (fderiv ℝ (U t + b t) x (direction i)) i = _
    rw [hfd]
    rfl
  rw [hdiv, H.sol.solenoidal t ht x hx2, H.b_solenoidal t ht x hx, add_zero]

/-- From (6.1) and `2 ≤ A ≤ R`, `‖b t x‖ ≤ 2 C_b (A / R)` and `‖fderiv ℝ (b t) x‖ ≤ 2 C_b (A / R²)`. -/
lemma LocalRescaledSetup.b_pointwise_bounds
    (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ)
    {t : ℝ} (ht : t ∈ Icc (-1) 0) {x : Space} (hx : x ∈ ball 0 R) :
    ‖b t x‖ ≤ 2 * C_b * (A / R) ∧ ‖fderiv ℝ (b t) x‖ ≤ 2 * C_b * (A / R ^ 2) := by
  have hR_pos : 0 < R := by linarith [H.hR100]
  have hA_pos : 0 < A := by linarith [H.hA]
  have hAR : A / R ≤ 1 := (div_le_one hR_pos).2 H.hRA
  have hR1 : 1 ≤ R := by linarith [H.hR100]
  have h_sub : A ^ 2 / R ^ 3 ≤ A / R := by
    have h1 : A / R ≤ R := hAR.trans hR1
    have h2 : A ^ 2 / R ^ 3 = (A / R) * ((A / R) / R) := by field_simp [hR_pos.ne']
    rw [h2]
    have h3 : (A / R) / R ≤ 1 := (div_le_one hR_pos).2 h1
    nlinarith [div_nonneg hA_pos.le hR_pos.le]
  have hhb := H.harm_bound t ht x hx
  have hrhs : C_b * (A / R + A ^ 2 / R ^ 3) ≤ 2 * C_b * (A / R) := by
    nlinarith [H.hCb_pos]
  have htot : ‖b t x‖ + R * ‖fderiv ℝ (b t) x‖ ≤ 2 * C_b * (A / R) := hhb.trans hrhs
  constructor
  · linarith [mul_nonneg hR_pos.le (norm_nonneg (fderiv ℝ (b t) x))]
  · have h1 : R * ‖fderiv ℝ (b t) x‖ ≤ 2 * C_b * (A / R) := by
      linarith [norm_nonneg (b t x)]
    have h2 : ‖fderiv ℝ (b t) x‖ ≤ (2 * C_b * (A / R)) / R := (le_div_iff₀' hR_pos).2 h1
    refine h2.trans (le_of_eq ?_)
    field_simp [hR_pos.ne']

/-- Rescaling identity for `L^p` norms on `cylMeasure 1` of continuous space-time fields:
the space-time Jacobian `(t₀ + ρ² τ, y + ρ z)` contributes `(ρ⁵)⁻¹`. -/
lemma cylNorm_rescale_rpow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {t₀ ρ α p : ℝ} {y : Space}
    (hρ : 0 < ρ) (hp : 1 ≤ p) (hα : 0 ≤ α)
    (hcont : ContinuousOn (Function.uncurry F) (Icc (t₀ - ρ ^ 2) t₀ ×ˢ closedBall y ρ)) :
    (cylNorm (fun τ z => α • F (t₀ + ρ ^ 2 * τ) (y + ρ • z)) (ENNReal.ofReal p)) ^ p =
      α ^ p * (ρ ^ 5)⁻¹ *
        ∫ t in Icc (t₀ - ρ ^ 2) t₀, ∫ x in ball y ρ, ‖F t x‖ ^ p := by
  let g : ℝ → Space → E := fun τ z => α • F (t₀ + ρ ^ 2 * τ) (y + ρ • z)
  have hΨ_maps : MapsTo (fun q : ℝ × Space => (t₀ + ρ ^ 2 * q.1, y + ρ • q.2))
      (Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space) 1)
      (Icc (t₀ - ρ ^ 2) t₀ ×ˢ closedBall y ρ) := by
    rintro ⟨τ, z⟩ ⟨⟨hτ1, hτ2⟩, hz⟩
    change -1 ≤ τ at hτ1
    change τ ≤ 0 at hτ2
    change z ∈ closedBall (0 : Space) 1 at hz
    refine ⟨⟨by dsimp only; nlinarith, by dsimp only; nlinarith⟩, ?_⟩
    dsimp only
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ]
    nlinarith
  have hg_cont : ContinuousOn (Function.uncurry g) (Icc (-1) 0 ×ˢ closedBall 0 1) := by
    have hΨ_cont : Continuous (fun q : ℝ × Space => (t₀ + ρ ^ 2 * q.1, y + ρ • q.2)) :=
      (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
        (continuous_const.add (continuous_snd.const_smul ρ))
    exact continuousOn_const.smul (hcont.comp hΨ_cont.continuousOn hΨ_maps)
  have hsub_cyl : Ioc (-(1 : ℝ) ^ 2) 0 ×ˢ ball (0 : Space) 1 ⊆ Icc (-1) 0 ×ˢ closedBall 0 1 := by
    norm_num
    exact Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hsub_cyl' : Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1 ⊆ Icc (-1) 0 ×ˢ closedBall 0 1 :=
    Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hfin_set : Fact (volume (Ioc (-(1 : ℝ) ^ 2) 0 ×ˢ ball (0 : Space) 1) < ⊤) := by
    refine ⟨?_⟩
    rw [Measure.volume_eq_prod ℝ Space, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_ball_lt_top
  have : IsFiniteMeasure (cylMeasure 1) := by
    unfold cylMeasure
    infer_instance
  have hmem : MemLp (Function.uncurry g) (ENNReal.ofReal p) (cylMeasure 1) := by
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall (0 : Space) 1)).exists_bound_of_continuousOn hg_cont
    unfold cylMeasure
    refine MemLp.of_bound ((hg_cont.mono hsub_cyl).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_ball)) M ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_ball)] with q hq
    exact hM q (hsub_cyl hq)
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    have : (0 : ℝ) < p := by linarith
    exact (ENNReal.ofReal_pos.2 this).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  unfold cylNorm
  rw [MemLp.eLpNorm_eq_integral_rpow_norm hp0 hptop hmem, hp_toReal]
  have hint_nn : 0 ≤ ∫ q, ‖Function.uncurry g q‖ ^ p ∂cylMeasure 1 :=
    integral_nonneg fun q => Real.rpow_nonneg (norm_nonneg _) p
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn p⁻¹),
    ← Real.rpow_mul hint_nn, inv_mul_cancel₀ (by linarith : p ≠ 0), Real.rpow_one]
  have h_int_g : IntegrableOn (fun q : ℝ × Space => ‖Function.uncurry g q‖ ^ p)
      (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ Space]
    have hcont_p : ContinuousOn (fun q : ℝ × Space => ‖Function.uncurry g q‖ ^ p)
        (Icc (-1) 0 ×ˢ closedBall 0 1) :=
      (hg_cont.norm).rpow_const fun _ _ => Or.inr (by linarith)
    exact (hcont_p.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0 : Space) 1))).mono_set hsub_cyl'
  simp only [cylMeasure, one_pow]
  rw [Measure.volume_eq_prod ℝ Space, setIntegral_prod _ h_int_g]
  have hspatial : ∀ τ : ℝ,
      (∫ z in ball (0 : Space) 1, ‖g τ z‖ ^ p) =
        α ^ p * (ρ ^ 3)⁻¹ * ∫ x in ball y ρ, ‖F (t₀ + ρ ^ 2 * τ) x‖ ^ p := by
    intro τ
    have hnorm_g : ∀ z : Space, ‖g τ z‖ ^ p =
        α ^ p * ‖F (t₀ + ρ ^ 2 * τ) (y + ρ • z)‖ ^ p := by
      intro z
      simp only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
      exact Real.mul_rpow hα (norm_nonneg _)
    simp_rw [hnorm_g, integral_const_mul, mul_assoc]
    congr 1
    let f_sp : Space → ℝ := fun w => ‖F (t₀ + ρ ^ 2 * τ) (y + w)‖ ^ p
    have h1 : (∫ z in ball (0 : Space) 1, f_sp (ρ • z)) =
        (ρ ^ 3)⁻¹ * ∫ w in ρ • ball (0 : Space) 1, f_sp w := by
      have hraw := Measure.setIntegral_comp_smul_of_pos volume f_sp (ball (0 : Space) 1) hρ
      rw [finrank_space, smul_eq_mul] at hraw
      exact hraw
    have hball_smul : ρ • ball (0 : Space) 1 = ball (0 : Space) ρ := by
      ext w
      rw [mem_smul_set_iff_inv_smul_mem₀ hρ.ne', mem_ball_zero_iff, mem_ball_zero_iff,
        norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_lt_iff₀ hρ, mul_one]
    have htrans : (∫ w in ball (0 : Space) ρ, f_sp w) =
        ∫ x in ball y ρ, ‖F (t₀ + ρ ^ 2 * τ) x‖ ^ p := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      have hshift := integral_add_left_eq_self (μ := volume)
        (fun x : Space => (ball y ρ).indicator (fun u => ‖F (t₀ + ρ ^ 2 * τ) u‖ ^ p) x) y
      rw [← hshift]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ ball (0 : Space) ρ
      · have hwy : y + w ∈ ball y ρ := by simpa [mem_ball, dist_eq_norm] using hw
        simp only [f_sp, indicator_of_mem, hw, hwy]
      · have hwy : y + w ∉ ball y ρ := by simpa [mem_ball, dist_eq_norm] using hw
        simp only [f_sp, indicator_of_notMem, hw, hwy, not_false_eq_true]
    rw [h1, hball_smul, htrans]
  simp only [Function.uncurry_apply_pair, hspatial, integral_const_mul]
  let G_t : ℝ → ℝ := fun t => ∫ x in ball y ρ, ‖F t x‖ ^ p
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have htime : (∫ τ in Ioc (-1 : ℝ) 0, G_t (t₀ + ρ ^ 2 * τ)) =
      (ρ ^ 2)⁻¹ * ∫ t in Icc (t₀ - ρ ^ 2) t₀, G_t t := by
    let g_t : ℝ → ℝ := fun σ => G_t (t₀ + σ)
    have h1 : (∫ τ in Ioc (-1 : ℝ) 0, g_t ((ρ ^ 2) • τ)) =
        (ρ ^ 2)⁻¹ * ∫ σ in (ρ ^ 2) • Ioc (-1 : ℝ) 0, g_t σ := by
      have hraw := Measure.setIntegral_comp_smul_of_pos volume g_t (Ioc (-1 : ℝ) 0) hρ2
      rw [Module.finrank_self, pow_one, smul_eq_mul] at hraw
      exact hraw
    have hIoc_smul : (ρ ^ 2) • Ioc (-1 : ℝ) 0 = Ioc (-(ρ ^ 2)) 0 := by
      ext σ
      rw [mem_smul_set_iff_inv_smul_mem₀ hρ2.ne']
      simp only [smul_eq_mul, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        have ha : -(ρ ^ 2) < σ := by
          have := mul_lt_mul_of_pos_left h1 hρ2
          rwa [mul_neg_one, ← mul_assoc, mul_inv_cancel₀ hρ2.ne', one_mul] at this
        have hb : σ ≤ 0 := by
          have := mul_le_mul_of_nonneg_left h2 hρ2.le
          rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hρ2.ne', one_mul] at this
        exact ⟨ha, hb⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · have := mul_lt_mul_of_pos_left h1 (inv_pos.2 hρ2)
          rwa [mul_neg, inv_mul_cancel₀ hρ2.ne'] at this
        · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hρ2.le) h2
    have htrans_t : (∫ σ in Ioc (-(ρ ^ 2)) 0, g_t σ) =
        ∫ t in Ioc (t₀ - ρ ^ 2) t₀, G_t t := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      have hshift := integral_add_left_eq_self (μ := volume)
        (fun t : ℝ => (Ioc (t₀ - ρ ^ 2) t₀).indicator G_t t) t₀
      rw [← hshift]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      by_cases hσ : σ ∈ Ioc (-(ρ ^ 2)) 0
      · have ht : t₀ + σ ∈ Ioc (t₀ - ρ ^ 2) t₀ := by
          simp only [mem_Ioc] at hσ ⊢; constructor <;> linarith
        simp [g_t, hσ, ht]
      · have ht : t₀ + σ ∉ Ioc (t₀ - ρ ^ 2) t₀ := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hσ ⊢
          rcases hσ with hσ | hσ
          · left; linarith
          · right; linarith
        simp [g_t, hσ, ht]
    change (∫ τ in Ioc (-1 : ℝ) 0, g_t ((ρ ^ 2) • τ)) = _
    rw [h1, hIoc_smul, htrans_t, setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [htime]
  ring

/-- On any backward cylinder inside `B_R × [-1, 0]`, the parabolically rescaled corrected
velocity `v`, drift `-b`, and modified pressure `P₀ + |b|² / 2` satisfy the Jia–Šverák
perturbed Navier–Stokes equation `driftEquation`. -/
lemma LocalRescaledSetup.rescaled_driftEquation
    (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ)
    {t₀ ρ : ℝ} {y : Space} (hρ_pos : 0 < ρ)
    (ht_sub : Icc (t₀ - ρ ^ 2) t₀ ⊆ Icc (-1) 0)
    (hy_sub : closedBall y ρ ⊆ ball 0 R) :
    driftEquation
      (fun τ z => ρ • V (t₀ + ρ ^ 2 * τ) (y + ρ • z))
      (fun τ z => -(ρ • b (t₀ + ρ ^ 2 * τ) (y + ρ • z)))
      (fun τ z => ρ ^ 2 *
        (P₀ (t₀ + ρ ^ 2 * τ) (y + ρ • z) +
          ‖b (t₀ + ρ ^ 2 * τ) (y + ρ • z)‖ ^ 2 / 2)) := by
  let v : Velocity := fun τ z => ρ • V (t₀ + ρ ^ 2 * τ) (y + ρ • z)
  let a : Velocity := fun τ z => -(ρ • b (t₀ + ρ ^ 2 * τ) (y + ρ • z))
  let P_mod : Pressure := fun t x => P₀ t x + ‖b t x‖ ^ 2 / 2
  let q : Pressure := fun τ z => ρ ^ 2 * P_mod (t₀ + ρ ^ 2 * τ) (y + ρ • z)
  have hR_pos : 0 < R := by linarith [H.hR100]
  have hB2R : ball (0 : Space) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  intro τ hτ z hz
  let t : ℝ := t₀ + ρ ^ 2 * τ
  let S_map : Space → Space := fun w => y + ρ • w
  let x : Space := S_map z
  have ht_Ioo : t ∈ Ioo (-1 : ℝ) 0 := by
    have htop : t₀ ≤ 0 := (ht_sub ⟨by nlinarith [sq_nonneg ρ], le_rfl⟩).2
    have hbot : -1 ≤ t₀ - ρ ^ 2 := (ht_sub ⟨le_rfl, by nlinarith [sq_nonneg ρ]⟩).1
    have h1 : -1 < t := by dsimp only [t]; nlinarith [hτ.1, sq_pos_of_pos hρ_pos]
    have h2 : t < 0 := by dsimp only [t]; nlinarith [hτ.2, sq_pos_of_pos hρ_pos]
    exact ⟨h1, h2⟩
  have ht_Icc : t ∈ Icc (-1 : ℝ) 0 := Ioo_subset_Icc_self ht_Ioo
  have hS_in_R : ∀ w ∈ ball (0 : Space) 1, S_map w ∈ ball (0 : Space) R := by
    intro w hw
    apply hy_sub
    rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall, dist_eq_norm]
    dsimp only [S_map]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
    nlinarith
  have hx_R : x ∈ ball (0 : Space) R := hS_in_R z hz
  have hx_2R : x ∈ ball (0 : Space) (2 * R) := hB2R hx_R
  have hS_fd : ∀ w, HasFDerivAt S_map (ρ • ContinuousLinearMap.id ℝ Space) w := by
    intro w
    have h1 : HasFDerivAt (fun u : Space => ρ • u) (ρ • ContinuousLinearMap.id ℝ Space) w :=
      (ρ • ContinuousLinearMap.id ℝ Space).hasFDerivAt
    have h2 := (hasFDerivAt_const y w).add h1
    rw [zero_add] at h2
    exact h2
  have hfd_vec : ∀ (F : Space → Space), ContDiffOn ℝ ∞ F (ball 0 (2 * R)) →
      ∀ w ∈ ball (0 : Space) 1,
        fderiv ℝ (fun u => ρ • F (S_map u)) w = (ρ ^ 2) • fderiv ℝ F (S_map w) := by
    intro F hF w hw
    have hw_2R : S_map w ∈ ball (0 : Space) (2 * R) := hB2R (hS_in_R w hw)
    have hdF : DifferentiableAt ℝ F (S_map w) :=
      (hF.contDiffAt (isOpen_ball.mem_nhds hw_2R)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun u => ρ • F (S_map u))
        (ρ • ((fderiv ℝ F (S_map w)).comp (ρ • ContinuousLinearMap.id ℝ Space))) w :=
      (hdF.hasFDerivAt.comp w (hS_fd w)).const_smul ρ
    rw [hcomp.fderiv]
    ext u j
    simp [sq, mul_assoc]
  have hV_cd : ContDiffOn ℝ ∞ (V t) (ball 0 (2 * R)) := smooth_slice_contDiffOn H.V_smooth ht_Icc
  have hb_cd : ContDiffOn ℝ ∞ (b t) (ball 0 (2 * R)) := smooth_slice_contDiffOn H.b_smooth ht_Icc
  have hdiv_a : divV (a τ) z = 0 := by
    have hfd_neg : fderiv ℝ (a τ) z = -((ρ ^ 2) • fderiv ℝ (b t) x) := by
      have : a τ = -(fun u => ρ • b t (S_map u)) := by ext u j; rfl
      rw [this, fderiv_neg, hfd_vec (b t) hb_cd z hz]
    have hsum : divV (a τ) z = -(ρ ^ 2 * divV (b t) x) := by
      simp only [divV, dx, hfd_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hsum, H.b_solenoidal t ht_Icc x hx_R, mul_zero, neg_zero]
  have hdiv_v : divV (v τ) z = 0 := by
    have hfd_v : fderiv ℝ (v τ) z = (ρ ^ 2) • fderiv ℝ (V t) x := hfd_vec (V t) hV_cd z hz
    have hsum : divV (v τ) z = ρ ^ 2 * divV (V t) x := by
      simp only [divV, dx, hfd_v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hsum, H.V_solenoidal ht_Icc hx_R, mul_zero]
  refine ⟨hdiv_a, hdiv_v, ?_⟩
  have htime_v : deriv (fun s => v s z) τ = (ρ ^ 3) • deriv (fun s => V s x) t := by
    have hV_open : ContDiffAt ℝ ∞ (Function.uncurry V) (t, x) :=
      (H.V_smooth.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)).contDiffAt
        ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht_Ioo, hx_2R⟩)
    have hVt_diff : DifferentiableAt ℝ (fun s => V s x) t := by
      have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => (s, x)) t :=
        contDiffAt_id.prodMk contDiffAt_const
      exact (hV_open.comp t h1).differentiableAt (by simp)
    have hlin : HasDerivAt (fun s : ℝ => t₀ + ρ ^ 2 * s) (ρ ^ 2) τ := by
      have h12 := (hasDerivAt_const τ t₀).add ((hasDerivAt_id τ).const_mul (ρ ^ 2))
      rw [zero_add, mul_one] at h12
      exact h12
    have hcomp : HasDerivAt (fun s => v s z) (ρ • (ρ ^ 2 • deriv (fun s => V s x) t)) τ :=
      (hVt_diff.hasDerivAt.scomp τ hlin).const_smul ρ
    rw [hcomp.deriv, smul_smul, mul_comm]
    rfl
  have hlap_v : lap (v τ) z = (ρ ^ 3) • lap (V t) x := by
    simp only [lap]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq_nhds : dx (v τ) i =ᶠ[𝓝 z] fun w => (ρ ^ 2) • dx (V t) i (S_map w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hw_fd : fderiv ℝ (v τ) w = (ρ ^ 2) • fderiv ℝ (V t) (S_map w) :=
        hfd_vec (V t) hV_cd w hw
      simp [dx, hw_fd]
    have hd_dVi : DifferentiableAt ℝ (dx (V t) i) x :=
      ((smooth_slice_contDiffOn (smooth_dx (by norm_num) isOpen_ball H.V_smooth i)
        ht_Icc).contDiffAt (isOpen_ball.mem_nhds hx_2R)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun w => (ρ ^ 2) • dx (V t) i (S_map w))
        ((ρ ^ 2) • ((fderiv ℝ (dx (V t) i) x).comp (ρ • ContinuousLinearMap.id ℝ Space))) z :=
      (hd_dVi.hasFDerivAt.comp z (hS_fd z)).const_smul (ρ ^ 2)
    rw [dx, heq_nhds.fderiv_eq, hcomp.fderiv]
    change (ρ ^ 2) • (fderiv ℝ (dx (V t) i) x (ρ • direction i)) = _
    rw [map_smul, smul_smul]
    rfl
  have hgrad_q : grad (q τ) z =
      (ρ ^ 3) • (grad (P₀ t) x + grad (fun w => ‖b t w‖ ^ 2 / 2) x) := by
    have hdP0 : DifferentiableAt ℝ (P₀ t) x :=
      ((smooth_slice_contDiffOn H.P₀_smooth ht_Icc).contDiffAt
        (isOpen_ball.mem_nhds hx_2R)).differentiableAt (by simp)
    have hdb : DifferentiableAt ℝ (b t) x :=
      (hb_cd.contDiffAt (isOpen_ball.mem_nhds hx_2R)).differentiableAt (by simp)
    have hdbsq : DifferentiableAt ℝ (fun w => ‖b t w‖ ^ 2 / 2) x := by
      simpa [div_eq_inv_mul] using (hdb.hasFDerivAt.norm_sq.const_mul (1 / 2 : ℝ)).differentiableAt
    have hdPmod : DifferentiableAt ℝ (P_mod t) x := hdP0.add hdbsq
    ext i
    simp only [grad, PiLp.toLp_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hcomp : HasFDerivAt (q τ)
        ((ρ ^ 2) • ((fderiv ℝ (P_mod t) x).comp (ρ • ContinuousLinearMap.id ℝ Space))) z :=
      (hdPmod.hasFDerivAt.comp z (hS_fd z)).const_mul (ρ ^ 2)
    have hadd := (hdP0.hasFDerivAt.add hdbsq.hasFDerivAt).fderiv
    rw [dx, hcomp.fderiv]
    change ρ ^ 2 * ((fderiv ℝ (P_mod t) x) (ρ • direction i)) = _
    rw [show P_mod t = P₀ t + fun w => ‖b t w‖ ^ 2 / 2 from rfl, hadd]
    simp [dx]
    ring
  have hconv1 : fderiv ℝ (v τ) z (a τ z + v τ z) = (ρ ^ 3) • fderiv ℝ (V t) x (U t x) := by
    have hfd_v : fderiv ℝ (v τ) z = (ρ ^ 2) • fderiv ℝ (V t) x := hfd_vec (V t) hV_cd z hz
    have hav : a τ z + v τ z = ρ • U t x := by
      ext j
      change (-(ρ • b t x) + ρ • V t x) j = (ρ • U t x) j
      rw [H.V_def t x]
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfd_v, hav]
    change (ρ ^ 2) • (fderiv ℝ (V t) x (ρ • U t x)) = _
    rw [map_smul, smul_smul]
    rfl
  have hconv2 : fderiv ℝ (a τ) z (v τ z) = -((ρ ^ 3) • fderiv ℝ (b t) x (V t x)) := by
    have hfd_neg : fderiv ℝ (a τ) z = -((ρ ^ 2) • fderiv ℝ (b t) x) := by
      have : a τ = -(fun u => ρ • b t (S_map u)) := by ext u j; rfl
      rw [this, fderiv_neg, hfd_vec (b t) hb_cd z hz]
    rw [hfd_neg]
    change -((ρ ^ 2) • (fderiv ℝ (b t) x (ρ • V t x))) = _
    rw [map_smul, smul_smul]
    rfl
  have hdb_x : DifferentiableAt ℝ (b t) x :=
    (hb_cd.contDiffAt (isOpen_ball.mem_nhds hx_2R)).differentiableAt (by simp)
  have hU_cd : ContDiffOn ℝ ∞ (U t) (ball 0 (2 * R)) :=
    smooth_slice_contDiffOn H.sol.velocity ht_Icc
  have hdU_x : DifferentiableAt ℝ (U t) x :=
    (hU_cd.contDiffAt (isOpen_ball.mem_nhds hx_2R)).differentiableAt (by simp)
  have hV_split : fderiv ℝ (V t) x (U t x) =
      fderiv ℝ (U t) x (U t x) + fderiv ℝ (b t) x (U t x) := by
    have hfun : V t = U t + b t := by ext w j; simp [H.V_def t w]
    rw [hfun, (hdU_x.hasFDerivAt.add hdb_x.hasFDerivAt).fderiv]
    rfl
  have hbV_split : fderiv ℝ (b t) x (V t x) =
      fderiv ℝ (b t) x (U t x) + grad (fun w => ‖b t w‖ ^ 2 / 2) x := by
    rw [H.V_def t x, map_add,
      curl_zero_convection_eq_grad_half_norm_sq (b t) x hdb_x (H.b_curl_free t ht_Icc x hx_R)]
  have heq_corr := H.corrected_eq t ht_Ioo x hx_R
  dsimp only [v, a, q] at htime_v hlap_v hconv1 hconv2 hgrad_q ⊢
  rw [htime_v, hlap_v, hconv1, hconv2, hgrad_q, hV_split, hbV_split]
  ext j
  have hj := congrArg (fun u : Space => u j) heq_corr
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at hj ⊢
  have hj3 := congrArg (fun r : ℝ => ρ ^ 3 * r) hj
  linarith

/-- Perturbed Caffarelli–Kohn–Nirenberg smallness lemma (6.3) (`eq:local-small`),
deduced from `JiaSverak21` by rescaling `V` with drift `-b` and modified pressure
`P₀ + |b|² / 2` to the unit cylinder. -/
lemma LocalRescaledSetup.local_small_regularity
    (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ)
    {ε_JS C_JS : ℝ} (hε_JS : 0 < ε_JS)
    (hJS_apply : ∀ (v a : Velocity) (q : Pressure),
      smooth v (closedBall 0 1) (Icc (-1) 0) →
      smooth a (closedBall 0 1) (Icc (-1) 0) →
      smooth q (closedBall 0 1) (Icc (-1) 0) →
      driftEquation v a q → cylNorm v 3 + cylNorm q (3 / 2) + cylNorm a 6 ≤ ε_JS →
      ∀ τ ∈ Ioc (-1 / 4 : ℝ) 0, ∀ z ∈ ball (0 : Space) (1 / 2), ‖v τ z‖ ≤ C_JS)
    {t₀ ρ : ℝ} {y : Space} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (ht_sub : Icc (t₀ - ρ ^ 2) t₀ ⊆ Icc (-1) 0)
    (hy_sub : closedBall y ρ ⊆ ball 0 R)
    (hV_small : ρ⁻¹ ^ 2 * (∫ t in Icc (t₀ - ρ ^ 2) t₀, ∫ x in ball y ρ, ‖V t x‖ ^ 3) ≤
      (ε_JS / 3) ^ 3)
    (hP_small : ρ⁻¹ ^ 2 * (∫ t in Icc (t₀ - ρ ^ 2) t₀, ∫ x in ball y ρ,
      |P₀ t x + ‖b t x‖ ^ 2 / 2| ^ (3 / 2 : ℝ)) ≤ (ε_JS / 3) ^ (3 / 2 : ℝ))
    (ha_small : ρ * (2 * C_b * (A / R)) * (4 * Real.pi / 3) ^ (1 / 6 : ℝ) ≤ ε_JS / 3) :
    ∀ σ ∈ Ioc (t₀ - (ρ / 2) ^ 2) t₀, ∀ x ∈ ball y (ρ / 2),
      ‖V σ x‖ ≤ C_JS / ρ ∧ ‖U σ x‖ ≤ (C_JS + 2 * C_b) / ρ := by
  let v : Velocity := fun τ z => ρ • V (t₀ + ρ ^ 2 * τ) (y + ρ • z)
  let a : Velocity := fun τ z => -(ρ • b (t₀ + ρ ^ 2 * τ) (y + ρ • z))
  let P_mod : Pressure := fun t x => P₀ t x + ‖b t x‖ ^ 2 / 2
  let q : Pressure := fun τ z => ρ ^ 2 * P_mod (t₀ + ρ ^ 2 * τ) (y + ρ • z)
  have hR_pos : 0 < R := by linarith [H.hR100]
  have hB2R : ball (0 : Space) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  let Ψ : ℝ × Space → ℝ × Space := fun p => (t₀ + ρ ^ 2 * p.1, y + ρ • p.2)
  have hΨ_smooth : ContDiff ℝ ∞ Ψ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_snd.const_smul ρ))
  have hΨ_maps_R : MapsTo Ψ (Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space) 1)
      (Icc (t₀ - ρ ^ 2) t₀ ×ˢ closedBall y ρ) := by
    rintro ⟨τ, z⟩ ⟨⟨hτ1, hτ2⟩, hz⟩
    change -1 ≤ τ at hτ1
    change τ ≤ 0 at hτ2
    change z ∈ closedBall (0 : Space) 1 at hz
    refine ⟨⟨by dsimp only [Ψ]; nlinarith, by dsimp only [Ψ]; nlinarith⟩, ?_⟩
    dsimp only [Ψ]
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ_pos]
    nlinarith
  have hΨ_maps_2R : MapsTo Ψ (Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space) 1)
      (Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) (2 * R)) :=
    hΨ_maps_R.mono_right (Set.prod_mono ht_sub (hy_sub.trans hB2R))
  have hv_smooth : smooth v (closedBall 0 1) (Icc (-1) 0) :=
    (H.V_smooth.comp hΨ_smooth.contDiffOn hΨ_maps_2R).const_smul ρ
  have ha_smooth : smooth a (closedBall 0 1) (Icc (-1) 0) :=
    ((H.b_smooth.comp hΨ_smooth.contDiffOn hΨ_maps_2R).const_smul ρ).neg
  have hPmod_smooth : smooth P_mod (ball 0 (2 * R)) (Icc (-1) 0) := by
    have hbsq : ContDiffOn ℝ ∞ (fun p : ℝ × Space => ‖Function.uncurry b p‖ ^ 2 / 2)
        (Icc (-1) 0 ×ˢ ball 0 (2 * R)) := by
      have heq : (fun p : ℝ × Space => ‖Function.uncurry b p‖ ^ 2 / 2) =
          fun p : ℝ × Space => (∑ i : Fin 3, (Function.uncurry b p i) ^ 2) * (1 / 2 : ℝ) := by
        ext p; rw [PiLp.norm_sq_eq_of_L2]; simp [div_eq_mul_inv]
      rw [heq]
      refine (ContDiffOn.sum fun i _ => ?_).mul contDiffOn_const
      let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      exact (proj.contDiff.comp_contDiffOn H.b_smooth).pow 2
    exact H.P₀_smooth.add hbsq
  have hq_smooth : smooth q (closedBall 0 1) (Icc (-1) 0) :=
    contDiffOn_const.mul (hPmod_smooth.comp hΨ_smooth.contDiffOn hΨ_maps_2R)
  have hdrift : driftEquation v a q := H.rescaled_driftEquation hρ_pos ht_sub hy_sub
  have hsub_dom : Icc (t₀ - ρ ^ 2) t₀ ×ˢ closedBall y ρ ⊆ Icc (-1) 0 ×ˢ ball 0 (2 * R) :=
    Set.prod_mono ht_sub (hy_sub.trans hB2R)
  have hv_norm : cylNorm v 3 ≤ ε_JS / 3 := by
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    have hpow := cylNorm_rescale_rpow (F := V) (t₀ := t₀) (ρ := ρ) (α := ρ) (p := 3) (y := y)
      hρ_pos (by norm_num) hρ_pos.le (H.V_smooth.continuousOn.mono hsub_dom)
    have hsimp : ρ ^ (3 : ℝ) * (ρ ^ 5)⁻¹ = ρ⁻¹ ^ 2 := by
      have h3nat : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3nat, Real.rpow_natCast]
      field_simp [hρ_pos.ne']
    have hpow3 : (cylNorm v (ENNReal.ofReal 3)) ^ (3 : ℝ) ≤ (ε_JS / 3) ^ (3 : ℝ) := by
      change (cylNorm (fun τ z => ρ • V (t₀ + ρ ^ 2 * τ) (y + ρ • z))
        (ENNReal.ofReal 3)) ^ (3 : ℝ) ≤ _
      rw [hpow, hsimp]
      have h3nat : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3nat]
      simp only [Real.rpow_natCast]
      exact hV_small
    have hnn : 0 ≤ cylNorm v (ENNReal.ofReal 3) := ENNReal.toReal_nonneg
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul hnn, ← Real.rpow_mul (by positivity : 0 ≤ ε_JS / 3)] at hle
    norm_num at hle
    exact hle
  have hq_norm : cylNorm q (3 / 2) ≤ ε_JS / 3 := by
    have h32 : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h32]
    have hpow := cylNorm_rescale_rpow (F := P_mod) (t₀ := t₀) (ρ := ρ) (α := ρ ^ 2)
      (p := 3 / 2) (y := y) hρ_pos (by norm_num) (sq_nonneg ρ)
      (hPmod_smooth.continuousOn.mono hsub_dom)
    have hsimp : (ρ ^ 2) ^ (3 / 2 : ℝ) * (ρ ^ 5)⁻¹ = ρ⁻¹ ^ 2 := by
      have h23 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ_pos.le, h23, Real.rpow_natCast]
      field_simp [hρ_pos.ne']
    have hpow32 : (cylNorm q (ENNReal.ofReal (3 / 2))) ^ (3 / 2 : ℝ) ≤
        (ε_JS / 3) ^ (3 / 2 : ℝ) := by
      change (cylNorm (fun τ z => (ρ ^ 2) • P_mod (t₀ + ρ ^ 2 * τ) (y + ρ • z))
        (ENNReal.ofReal (3 / 2))) ^ (3 / 2 : ℝ) ≤ _
      rw [hpow, hsimp]
      simpa [P_mod, Real.norm_eq_abs] using hP_small
    have hnn : 0 ≤ cylNorm q (ENNReal.ofReal (3 / 2)) := ENNReal.toReal_nonneg
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow32 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul hnn, ← Real.rpow_mul (by positivity : 0 ≤ ε_JS / 3)] at hle
    norm_num at hle
    exact hle
  have ha_norm : cylNorm a 6 ≤ ε_JS / 3 := by
    let M : ℝ := ρ * (2 * C_b * (A / R))
    have hCb_pos := H.hCb_pos
    have hA_pos : 0 < A := by linarith [H.hA]
    have hM_nn : 0 ≤ M := by positivity
    have hsub_cyl : Ioc (-(1 : ℝ) ^ 2) 0 ×ˢ ball (0 : Space) 1 ⊆ Icc (-1) 0 ×ˢ closedBall 0 1 := by
      norm_num
      exact Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
    have ha_meas : AEStronglyMeasurable (Function.uncurry a) (cylMeasure 1) :=
      (ha_smooth.continuousOn.mono hsub_cyl).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_ball)
    have ha_ae : ∀ᵐ p ∂cylMeasure 1, ‖Function.uncurry a p‖ ≤ M := by
      rw [cylMeasure, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_ball)]
      refine Eventually.of_forall ?_
      rintro ⟨τ, z⟩ ⟨hτ, hz⟩
      have ht_mem : t₀ + ρ ^ 2 * τ ∈ Icc (-1) 0 :=
        ht_sub ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
      have hx_mem : y + ρ • z ∈ ball (0 : Space) R := by
        apply hy_sub
        rw [mem_ball_zero_iff] at hz
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hρ_pos]
        nlinarith
      have hb_le := (H.b_pointwise_bounds ht_mem hx_mem).1
      simp only [Function.uncurry, a, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      exact mul_le_mul_of_nonneg_left hb_le hρ_pos.le
    have hbound : eLpNorm (Function.uncurry a) 6 (cylMeasure 1) ≤
        (cylMeasure 1 univ) ^ ((6 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal M :=
      eLpNorm_le_of_ae_bound ha_meas ha_ae
    have hvol_cyl : cylMeasure 1 univ = ENNReal.ofReal (4 * Real.pi / 3) := by
      simp only [cylMeasure, one_pow, Measure.restrict_apply_univ]
      rw [Measure.volume_eq_prod ℝ Space, Measure.prod_prod, Real.volume_Ioc,
        EuclideanSpace.volume_ball_fin_three]
      norm_num
      ring_nf
    rw [hvol_cyl, show ((6 : ℝ≥0∞).toReal)⁻¹ = (1 / 6 : ℝ) by norm_num, mul_comm] at hbound
    have hfin_rhs : ENNReal.ofReal M * (ENNReal.ofReal (4 * Real.pi / 3)) ^ (1 / 6 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    have hfin_lhs : eLpNorm (Function.uncurry a) 6 (cylMeasure 1) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_rhs hbound
    have htoReal := (ENNReal.toReal_le_toReal hfin_lhs hfin_rhs).2 hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn,
      ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 4 * Real.pi / 3) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)] at htoReal
    exact (htoReal : cylNorm a 6 ≤ _).trans ha_small
  have hsum : cylNorm v 3 + cylNorm q (3 / 2) + cylNorm a 6 ≤ ε_JS := by
    linarith
  have hJS_out := hJS_apply v a q hv_smooth ha_smooth hq_smooth hdrift hsum
  intro σ hσ x hx
  let τ : ℝ := (σ - t₀) / ρ ^ 2
  let z : Space := ρ⁻¹ • (x - y)
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hτ_mem : τ ∈ Ioc (-1 / 4 : ℝ) 0 := by
    rcases hσ with ⟨hσ1, hσ2⟩
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hρ2]; linarith
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hρ2.le
  have hz_mem : z ∈ ball (0 : Space) (1 / 2) := by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos]
    change ρ⁻¹ * ‖x - y‖ < 1 / 2
    rw [inv_mul_lt_iff₀ hρ_pos]
    linarith
  have hv_le : ‖v τ z‖ ≤ C_JS := hJS_out τ hτ_mem z hz_mem
  have hσ_eq : t₀ + ρ ^ 2 * τ = σ := by
    simp only [τ]
    field_simp [hρ2.ne']
    ring
  have hx_eq : y + ρ • z = x := by
    simp [z, smul_smul, mul_inv_cancel₀ hρ_pos.ne']
  have hv_val : ‖v τ z‖ = ρ * ‖V σ x‖ := by
    simp [v, hσ_eq, hx_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
  rw [hv_val] at hv_le
  have hV_bound : ‖V σ x‖ ≤ C_JS / ρ := (le_div_iff₀' hρ_pos).2 hv_le
  refine ⟨hV_bound, ?_⟩
  have hσ_Icc : σ ∈ Icc (-1 : ℝ) 0 :=
    ht_sub ⟨by linarith [hσ.1, hρ2], hσ.2⟩
  have hx_R : x ∈ ball (0 : Space) R :=
    hy_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
  have hb_le : ‖b σ x‖ ≤ 2 * C_b := by
    have hAR : A / R ≤ 1 := (div_le_one (by linarith [H.hR100])).2 H.hRA
    have h1 := (H.b_pointwise_bounds hσ_Icc hx_R).1
    nlinarith [H.hCb_pos]
  have hU_eq : U σ x = V σ x - b σ x := by
    rw [H.V_def σ x, add_sub_cancel_right]
  calc ‖U σ x‖
      = ‖V σ x - b σ x‖ := by rw [hU_eq]
    _ ≤ ‖V σ x‖ + ‖b σ x‖ := norm_sub_le _ _
    _ ≤ C_JS / ρ + 2 * C_b := add_le_add hV_bound hb_le
    _ ≤ C_JS / ρ + (2 * C_b) / ρ := by
        gcongr
        rw [le_div_iff₀ hρ_pos]
        nlinarith [H.hCb_pos]
    _ = (C_JS + 2 * C_b) / ρ := by ring

end BasicSetupBounds
end CriticalFlow.Short
