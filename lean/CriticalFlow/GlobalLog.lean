-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Definitions
public import CriticalFlow.Claims

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Pointwise

/-! # Quantitative Orlicz blowup from the double-exponential critical bound (Corollary 5.2)

We prove `GlobalBound → GlobalOrlicz` (Corollary 5.2 of the manuscript) by the running
supremum method, taking as named typed outside textbook inputs only:
* `BoundedMildWellPosed`: standard quantitative local existence (`t ∈ [t₀, t₀ + c / M²]`)
  and uniqueness of bounded mild solutions to the 3D incompressible Navier-Stokes equations;
* `BoundedClassicalContinuation`: standard continuation of classical finite-energy solutions
  past `T` when the velocity is uniformly bounded on `[0, T) × ℝ³`.

Every `sSup` is accompanied by explicit `Nonempty` and `BddAbove` lemmas, and every Bochner
integral is accompanied by an explicit `Integrable` / `IntegrableOn` proof. -/

section ClassicalFlowEstimates

/-- Restricting `finiteEnergy` from `[0, T)` to a compact subinterval `[a, b] ⊆ [0, T)` with `a < b`. -/
lemma finiteEnergy_restrict_Icc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < T)
    (hv : smooth v univ (Ico 0 T)) (hE : finiteEnergy v (Ico 0 T)) :
    finiteEnergy v (Icc a b) := by
  intro J hJ hJsub j
  have hsub : Icc a b ⊆ Ico 0 T := fun s hs => ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
  obtain ⟨B, hB⟩ := hE J hJ (hJsub.trans hsub) j
  refine ⟨B, fun t ht => ?_⟩
  have hsub_prod : Icc a b ×ˢ (univ : Set Space) ⊆ Ico 0 T ×ˢ (univ : Set Space) :=
    prod_mono hsub Subset.rfl
  have hu_small : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set Space)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hu_big : UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set Space)) :=
    (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hveq : (fun x : Space =>
      iteratedFDerivWithin ℝ j (Function.uncurry v) (Icc a b ×ˢ univ) (t, x)) =
      (fun x : Space =>
      iteratedFDerivWithin ℝ j (Function.uncurry v) (Ico 0 T ×ˢ univ) (t, x)) := by
    ext1 x
    exact iteratedFDerivWithin_subset hsub_prod hu_small hu_big (hv.of_le (by exact_mod_cast le_top))
      ⟨hJsub ht, mem_univ x⟩
  rw [hveq]
  exact hB t ht

/-- A `ClassicalFlow` on `[0, T)` restricts to a `ClassicalFlow` on `[a, b]` for `0 ≤ a < b < T`. -/
lemma ClassicalFlow.restrict_Icc {u : Velocity} {p : Pressure} {T a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < T) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    ClassicalFlow u p (Icc a b) where
  velocity := hFlow.velocity.mono (prod_mono (fun s hs => ⟨ha.trans hs.1, hs.2.trans_lt hb⟩) Subset.rfl)
  pressure := hFlow.pressure.mono (prod_mono (fun s hs => ⟨ha.trans hs.1, hs.2.trans_lt hb⟩) Subset.rfl)
  solenoidal := fun t ht x hx => hFlow.solenoidal t ⟨ha.trans ht.1, ht.2.trans_lt hb⟩ x hx
  momentum := by
    intro t ht x hx
    rw [interior_Icc] at ht
    have ht' : t ∈ interior (Ico 0 T) := by
      rw [interior_Ico]
      exact ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
    exact hFlow.momentum t ht' x hx
  u_energy := finiteEnergy_restrict_Icc ha hab hb hFlow.velocity hFlow.u_energy
  p_energy := finiteEnergy_restrict_Icc ha hab hb hFlow.pressure hFlow.p_energy

/-- Spatial smoothness of each time slice `u s` of a `ClassicalFlow` on `[0, T)`. -/
lemma ClassicalFlow.contDiff_slice_Ico {u : Velocity} {p : Pressure} {T s : ℝ}
    (hs : s ∈ Ico 0 T) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    ContDiff ℝ ∞ (u s) := by
  have hmap : ContDiff ℝ ∞ (fun x : Space => (s, x)) :=
    contDiff_const.prodMk contDiff_id
  have hsub : ∀ x : Space, (s, x) ∈ Ico 0 T ×ˢ (univ : Set Space) :=
    fun x => ⟨hs, mem_univ x⟩
  exact hFlow.velocity.comp_contDiff hmap hsub

/-- Spatial `j`-th Fréchet derivative of `u s` is bounded pointwise by the space-time
`j`-th Fréchet derivative within `[0, T) × ℝ³`. -/
lemma ClassicalFlow.norm_iteratedFDeriv_slice_le_Ico {u : Velocity} {p : Pressure} {T s : ℝ}
    (hs : s ∈ Ico 0 T) (hFlow : ClassicalFlow u p (Ico 0 T)) (j : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ j (u s) x‖ ≤
      ‖iteratedFDerivWithin ℝ j (Function.uncurry u) (Ico 0 T ×ˢ univ) (s, x)‖ := by
  let U := Function.uncurry u
  let S : Set (ℝ × Space) := Ico 0 T ×ˢ univ
  let S' : Set (ℝ × Space) := Ico (-s) (T - s) ×ˢ univ
  let f : ℝ × Space → Space := fun z => U ((s, (0 : Space)) + z)
  let g : Space →L[ℝ] ℝ × Space := ContinuousLinearMap.inr ℝ ℝ Space
  have huS' : UniqueDiffOn ℝ S' := (uniqueDiffOn_Ico (-s) (T - s)).prod uniqueDiffOn_univ
  have hvadd : (s, (0 : Space)) +ᵥ S' = S := by
    ext ⟨τ, y⟩
    simp only [S, S', mem_vadd_set, mem_prod, mem_Ico, mem_univ, and_true, vadd_eq_add]
    constructor
    · rintro ⟨⟨τ', y'⟩, hτ', hpt⟩
      have h1 : s + τ' = τ := congrArg Prod.fst hpt
      constructor <;> linarith [hτ'.1, hτ'.2]
    · intro hτ
      refine ⟨(τ - s, y), ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
      ext <;> simp
  have hf : ContDiffOn ℝ ∞ f S' := by
    have hadd : ContDiff ℝ ∞ (fun z : ℝ × Space => (s, (0 : Space)) + z) :=
      contDiff_const.add contDiff_id
    refine hFlow.velocity.comp hadd.contDiffOn ?_
    intro z hz
    change (s, (0 : Space)) + z ∈ S
    rw [← hvadd]
    exact ⟨z, hz, rfl⟩
  have hpre : g ⁻¹' S' = univ := by
    ext y
    simp only [S', g, mem_preimage, ContinuousLinearMap.inr_apply, mem_prod, mem_Ico, mem_univ,
      and_true, iff_true]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hgx : g x ∈ S' := by
    have : x ∈ g ⁻¹' S' := by simp [hpre]
    exact this
  have hcomp : f ∘ g = u s := by
    ext1 y
    simp [f, g, U]
  have h1 : iteratedFDeriv ℝ j (u s) x =
      (iteratedFDerivWithin ℝ j f S' (g x)).compContinuousLinearMap (fun _ => g) := by
    rw [← hcomp, ← iteratedFDerivWithin_univ]
    have hu_pre : UniqueDiffOn ℝ (g ⁻¹' S') := by rw [hpre]; exact uniqueDiffOn_univ
    simpa [hpre] using
      g.iteratedFDerivWithin_comp_right (n := (∞ : ℕ∞ω)) hf huS' hu_pre hgx (by exact_mod_cast le_top)
  have h2 : iteratedFDerivWithin ℝ j f S' (g x) = iteratedFDerivWithin ℝ j U S (s, x) := by
    have hshift :=
      iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := U) (s := S') j (s, (0 : Space)) (g x)
    have hpt : (s, (0 : Space)) + g x = (s, x) := by
      ext <;> simp [g]
    change iteratedFDerivWithin ℝ j (fun z => U ((s, (0 : Space)) + z)) S' (g x) =
      iteratedFDerivWithin ℝ j U S (s, x)
    rw [hshift, hvadd, hpt]
  rw [h1, h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hgnorm : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    simp [g, Prod.norm_def]
  have hprod : (∏ _ : Fin j, ‖g‖) ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg g) hgnorm
  calc
    ‖iteratedFDerivWithin ℝ j U S (s, x)‖ * ∏ _ : Fin j, ‖g‖
        ≤ ‖iteratedFDerivWithin ℝ j U S (s, x)‖ * 1 :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDerivWithin ℝ j U S (s, x)‖ := mul_one _

/-- Unit norm of coordinate basis vectors in `Space`. -/
lemma norm_direction_log (i : Fin 3) : ‖direction i‖ = 1 := by
  simp [direction, PiLp.norm_single]

/-- `ContDiff ℝ ∞` is preserved by `dx`. -/
lemma contDiff_dx {f : Space → Space} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (dx f i) := by
  unfold dx
  exact (hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const

/-- `HasDerivAt` of a function along a coordinate line `t ↦ f (z + t • direction i)`. -/
lemma hasDerivAt_line_dx {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (z : Space) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => f (z + τ • direction i)) (dx f i (z + t • direction i)) t := by
  have hline : HasDerivAt (fun τ : ℝ => z + τ • direction i) (direction i) t := by
    simpa using ((hasDerivAt_id t).smul_const (direction i)).const_add z
  have hdf : DifferentiableAt ℝ f (z + t • direction i) :=
    (hf.differentiable (by simp)).differentiableAt
  exact hdf.hasFDerivAt.comp_hasDerivAt t hline

/-- 1D Fundamental Theorem of Calculus inequality on `[0, 1]` in `ℝ≥0∞` form. -/
lemma ennorm_eval_zero_le_lintegral_Icc {φ φ' : ℝ → Space}
    (hφ : Continuous φ) (hφ' : Continuous φ')
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) :
    ENNReal.ofReal ‖φ 0‖ ≤
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖φ t‖) +
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖φ' t‖) := by
  let ψ : ℝ → Space := fun t => (1 - t) • φ t
  let ψ' : ℝ → Space := fun t => (1 - t) • φ' t + (-1 : ℝ) • φ t
  have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t _
    have h1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1 : ℝ) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    exact h1.smul (hderiv t)
  have hψ'_cont : Continuous ψ' := by
    unfold ψ'
    fun_prop
  have hint_eq : ∫ t in (0 : ℝ)..1, ψ' t = ψ 1 - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv (hψ'_cont.intervalIntegrable 0 1)
  have hψ0 : ψ 1 - ψ 0 = - φ 0 := by simp [ψ]
  have hnorm_eq : ‖φ 0‖ = ‖∫ t in (0 : ℝ)..1, ψ' t‖ := by
    rw [hint_eq, hψ0, norm_neg]
  have hbound : ‖φ 0‖ ≤ (∫ t in Icc (0 : ℝ) 1, ‖φ t‖) + (∫ t in Icc (0 : ℝ) 1, ‖φ' t‖) := by
    rw [hnorm_eq, intervalIntegral.integral_of_le zero_le_one]
    calc
      ‖∫ t in Ioc (0 : ℝ) 1, ψ' t‖
          ≤ ∫ t in Ioc (0 : ℝ) 1, ‖ψ' t‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Icc (0 : ℝ) 1, ‖ψ' t‖ := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
      _ ≤ ∫ t in Icc (0 : ℝ) 1, (‖φ t‖ + ‖φ' t‖) := by
            refine setIntegral_mono_on hψ'_cont.norm.integrableOn_Icc
              (hφ.norm.add hφ'.norm).integrableOn_Icc measurableSet_Icc fun t ht => ?_
            calc
              ‖(1 - t) • φ' t + (-1 : ℝ) • φ t‖
                  ≤ ‖(1 - t) • φ' t‖ + ‖(-1 : ℝ) • φ t‖ := norm_add_le _ _
              _ = |1 - t| * ‖φ' t‖ + ‖φ t‖ := by simp [norm_smul]
              _ ≤ 1 * ‖φ' t‖ + ‖φ t‖ := by
                    gcongr
                    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
                    linarith [ht.1]
              _ = ‖φ t‖ + ‖φ' t‖ := by ring
      _ = (∫ t in Icc (0 : ℝ) 1, ‖φ t‖) + (∫ t in Icc (0 : ℝ) 1, ‖φ' t‖) :=
            integral_add hφ.norm.integrableOn_Icc hφ'.norm.integrableOn_Icc
  calc
    ENNReal.ofReal ‖φ 0‖
        ≤ ENNReal.ofReal ((∫ t in Icc (0 : ℝ) 1, ‖φ t‖) + (∫ t in Icc (0 : ℝ) 1, ‖φ' t‖)) :=
          ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, ‖φ t‖) +
          ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, ‖φ' t‖) :=
          ENNReal.ofReal_add (integral_nonneg fun _ => norm_nonneg _)
            (integral_nonneg fun _ => norm_nonneg _)
    _ = (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖φ t‖) +
          (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖φ' t‖) := by
          rw [ofReal_integral_eq_lintegral_ofReal hφ.norm.integrableOn_Icc
                (Eventually.of_forall fun _ => norm_nonneg _),
              ofReal_integral_eq_lintegral_ofReal hφ'.norm.integrableOn_Icc
                (Eventually.of_forall fun _ => norm_nonneg _)]

/-- Forward measure-preserving equivalence `Space ≃ᵐ ℝ × (ℝ × ℝ)`. -/
def spaceEquivR3 : Space ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))))

/-- Inverse measure-preserving equivalence `ℝ × (ℝ × ℝ) ≃ᵐ Space`. -/
def r3EquivSpace : ℝ × (ℝ × ℝ) ≃ᵐ Space := spaceEquivR3.symm

lemma measurePreserving_r3EquivSpace : MeasurePreserving r3EquivSpace volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))
      volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  exact (h3.comp (h2.comp h1)).symm

lemma r3EquivSpace_apply (t₀ t₁ t₂ : ℝ) :
    r3EquivSpace (t₀, (t₁, t₂)) =
      t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2 := by
  let v : Space := t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2
  apply spaceEquivR3.injective
  have hlhs : spaceEquivR3 (r3EquivSpace (t₀, (t₁, t₂))) = (t₀, (t₁, t₂)) :=
    spaceEquivR3.apply_symm_apply _
  have hrhs : spaceEquivR3 v = (v 0, (v 1, v 2)) := rfl
  rw [hlhs, hrhs]
  ext <;> simp [v, direction]

/-- Helper bounding nested `[0, 1]³` Lebesgue integral by `1 + ∫⁻ z : Space, ofReal (‖F z‖^2)`. -/
lemma triple_Icc_lintegral_le_one_add_sq {F : Space → Space} (hF : Continuous F) (x : Space) :
    (∫⁻ t₀ in Icc (0 : ℝ) 1, ∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
      ENNReal.ofReal ‖F (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖) ≤
      1 + ∫⁻ z : Space, ENNReal.ofReal (‖F z‖ ^ 2) := by
  have hF_meas : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (‖F (x + r3EquivSpace p)‖ ^ 2)) := by
    have hc : Continuous (fun z : Space => ENNReal.ofReal (‖F (x + z)‖ ^ 2)) :=
      ENNReal.continuous_ofReal.comp (((hF.comp (continuous_const.add continuous_id)).norm).pow 2)
    exact hc.measurable.comp r3EquivSpace.measurable
  have h1d : ∀ {g : ℝ → ℝ≥0∞}, Measurable g →
      (∫⁻ t in Icc (0 : ℝ) 1, (1 + g t)) ≤ 1 + ∫⁻ t : ℝ, g t := by
    intro g _
    rw [lintegral_add_left measurable_const]
    have hvol : (∫⁻ _ in Icc (0 : ℝ) 1, (1 : ℝ≥0∞)) = 1 := by
      simp [Real.volume_Icc]
    rw [hvol]
    exact add_le_add_right (lintegral_mono' Measure.restrict_le_self le_rfl) 1
  have hpoint : ∀ t₀ t₁ t₂ : ℝ,
      ENNReal.ofReal ‖F (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖ ≤
        1 + ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, (t₁, t₂)))‖ ^ 2) := by
    intro t₀ t₁ t₂
    have h_eq : x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2 =
        x + r3EquivSpace (t₀, (t₁, t₂)) := by
      rw [r3EquivSpace_apply]
      abel
    rw [h_eq]
    set r := ‖F (x + r3EquivSpace (t₀, (t₁, t₂)))‖
    have hr : r ≤ 1 + r ^ 2 := by
      nlinarith [sq_nonneg (r - 1), norm_nonneg (F (x + r3EquivSpace (t₀, (t₁, t₂))))]
    calc
      ENNReal.ofReal r ≤ ENNReal.ofReal (1 + r ^ 2) := ENNReal.ofReal_le_ofReal hr
      _ = 1 + ENNReal.ofReal (r ^ 2) := by
        rw [ENNReal.ofReal_add zero_le_one (sq_nonneg r), ENNReal.ofReal_one]
  have h_fub :
      (∫⁻ t₀ : ℝ, ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ,
        ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, (t₁, t₂)))‖ ^ 2)) =
      ∫⁻ z : Space, ENNReal.ofReal (‖F z‖ ^ 2) := by
    have hinner : ∀ t₀ : ℝ,
        (∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, (t₁, t₂)))‖ ^ 2)) =
        ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, q))‖ ^ 2) := fun t₀ =>
      (lintegral_prod (fun q : ℝ × ℝ => ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, q))‖ ^ 2))
        (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    simp_rw [hinner]
    rw [← lintegral_prod (fun p : ℝ × (ℝ × ℝ) => ENNReal.ofReal (‖F (x + r3EquivSpace p)‖ ^ 2))
      hF_meas.aemeasurable]
    change (∫⁻ z : ℝ × (ℝ × ℝ), ENNReal.ofReal (‖F (x + r3EquivSpace z)‖ ^ 2)) = _
    rw [measurePreserving_r3EquivSpace.lintegral_comp_emb
      r3EquivSpace.measurableEmbedding (fun z => ENNReal.ofReal (‖F (x + z)‖ ^ 2))]
    exact lintegral_add_left_eq_self (fun z => ENNReal.ofReal (‖F z‖ ^ 2)) x
  calc
    (∫⁻ t₀ in Icc (0 : ℝ) 1, ∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
        ENNReal.ofReal ‖F (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖)
        ≤ ∫⁻ t₀ in Icc (0 : ℝ) 1, ∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
            (1 + ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, (t₁, t₂)))‖ ^ 2)) := by
          refine lintegral_mono fun t₀ => lintegral_mono fun t₁ => lintegral_mono fun t₂ => ?_
          exact hpoint t₀ t₁ t₂
    _ ≤ ∫⁻ t₀ in Icc (0 : ℝ) 1, ∫⁻ t₁ in Icc (0 : ℝ) 1,
          (1 + ∫⁻ t₂ : ℝ, ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, (t₁, t₂)))‖ ^ 2)) := by
          refine lintegral_mono fun t₀ => lintegral_mono fun t₁ => h1d ?_
          exact hF_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    _ ≤ ∫⁻ t₀ in Icc (0 : ℝ) 1,
          (1 + ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, (t₁, t₂)))‖ ^ 2)) := by
          refine lintegral_mono fun t₀ => h1d ?_
          have hm : Measurable (fun q : ℝ × ℝ =>
              ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, q))‖ ^ 2)) :=
            hF_meas.comp (measurable_const.prodMk measurable_id)
          exact hm.lintegral_prod_right'
    _ ≤ 1 + ∫⁻ t₀ : ℝ, ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ,
          ENNReal.ofReal (‖F (x + r3EquivSpace (t₀, (t₁, t₂)))‖ ^ 2) := by
          refine h1d ?_
          have hm2 : Measurable (fun p : ℝ × ℝ =>
              ∫⁻ t₂ : ℝ, ENNReal.ofReal (‖F (x + r3EquivSpace (p.1, (p.2, t₂)))‖ ^ 2)) := by
            have hswap : Measurable (fun q : (ℝ × ℝ) × ℝ =>
                ENNReal.ofReal (‖F (x + r3EquivSpace (q.1.1, (q.1.2, q.2)))‖ ^ 2)) :=
              hF_meas.comp MeasurableEquiv.prodAssoc.measurable
            exact hswap.lintegral_prod_right'
          exact hm2.lintegral_prod_right'
    _ = 1 + ∫⁻ z : Space, ENNReal.ofReal (‖F z‖ ^ 2) := by rw [h_fub]

/-- Optional directional derivative operator `dxOpt b i f`: applies `dx f i` when `b = true`. -/
def dxOpt (b : Bool) (i : Fin 3) (f : Space → Space) : Space → Space :=
  if b then dx f i else f

/-- Mixed coordinate partial derivative indexed by `(b₀, b₁, b₂) : Bool × Bool × Bool`. -/
def dxCube (b₀ b₁ b₂ : Bool) (g : Space → Space) : Space → Space :=
  dxOpt b₂ 2 (dxOpt b₁ 1 (dxOpt b₀ 0 g))

/-- Number of active derivatives in `(b₀, b₁, b₂)`. -/
def dxOrder (b₀ b₁ b₂ : Bool) : ℕ :=
  (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)

lemma contDiff_dxOpt {f : Space → Space} (hf : ContDiff ℝ ∞ f) (b : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ (dxOpt b i f) := by
  cases b <;> simp [dxOpt, hf, contDiff_dx]

lemma contDiff_dxCube {g : Space → Space} (hg : ContDiff ℝ ∞ g) (b₀ b₁ b₂ : Bool) :
    ContDiff ℝ ∞ (dxCube b₀ b₁ b₂ g) :=
  contDiff_dxOpt (contDiff_dxOpt (contDiff_dxOpt hg b₀ 0) b₁ 1) b₂ 2

/-- Norm of `iteratedFDeriv ℝ k (dx f i) z` is bounded by `‖iteratedFDeriv ℝ (k + 1) f z‖`. -/
lemma norm_iteratedFDeriv_dx_le {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (k : ℕ) (z : Space) :
    ‖iteratedFDeriv ℝ k (dx f i) z‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
  let evalDir : (Space →L[ℝ] Space) →L[ℝ] Space := ContinuousLinearMap.apply ℝ Space (direction i)
  have heval_norm : ‖evalDir‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    simpa [evalDir, norm_direction_log] using L.le_opNorm (direction i)
  have hfderiv_smooth : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)
  have hcomp : dx f i = evalDir ∘ (fderiv ℝ f) := rfl
  rw [hcomp]
  calc
    ‖iteratedFDeriv ℝ k (evalDir ∘ fderiv ℝ f) z‖
        ≤ ‖evalDir‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ :=
          evalDir.norm_iteratedFDeriv_comp_left hfderiv_smooth.contDiffAt (by exact_mod_cast le_top)
    _ ≤ 1 * ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ :=
          mul_le_mul_of_nonneg_right heval_norm (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
          rw [one_mul, norm_iteratedFDeriv_fderiv]

lemma norm_dxCube_le_iteratedFDeriv {g : Space → Space} (hg : ContDiff ℝ ∞ g)
    (b₀ b₁ b₂ : Bool) (z : Space) :
    ‖dxCube b₀ b₁ b₂ g z‖ ≤ ‖iteratedFDeriv ℝ (dxOrder b₀ b₁ b₂) g z‖ := by
  have step : ∀ {f : Space → Space}, ContDiff ℝ ∞ f → ∀ (b : Bool) (i : Fin 3) (k : ℕ),
      ‖iteratedFDeriv ℝ k (dxOpt b i f) z‖ ≤
        ‖iteratedFDeriv ℝ (k + if b then 1 else 0) f z‖ := by
    intro f hf b i k
    cases b with
    | false => simp [dxOpt]
    | true => simpa [dxOpt] using norm_iteratedFDeriv_dx_le hf i k z
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := dxCube b₀ b₁ b₂ g) (x := z)]
  unfold dxCube dxOrder
  have h0 : ContDiff ℝ ∞ (dxOpt b₀ 0 g) := contDiff_dxOpt hg b₀ 0
  have h1 : ContDiff ℝ ∞ (dxOpt b₁ 1 (dxOpt b₀ 0 g)) := contDiff_dxOpt h0 b₁ 1
  calc
    ‖iteratedFDeriv ℝ 0 (dxOpt b₂ 2 (dxOpt b₁ 1 (dxOpt b₀ 0 g))) z‖
        ≤ ‖iteratedFDeriv ℝ (0 + if b₂ then 1 else 0) (dxOpt b₁ 1 (dxOpt b₀ 0 g)) z‖ :=
          step h1 b₂ 2 0
    _ ≤ ‖iteratedFDeriv ℝ ((0 + if b₂ then 1 else 0) + if b₁ then 1 else 0) (dxOpt b₀ 0 g) z‖ :=
          step h0 b₁ 1 _
    _ ≤ ‖iteratedFDeriv ℝ (((0 + if b₂ then 1 else 0) + if b₁ then 1 else 0) + if b₀ then 1 else 0) g z‖ :=
          step hg b₀ 0 _
    _ = ‖iteratedFDeriv ℝ ((if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)) g z‖ := by
          cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl

/-- Converting `eLpNorm F 2 volume ≤ B` into `∫⁻ z, ofReal (‖F z‖ ^ 2) ≤ (B : ℝ≥0∞) ^ 2`. -/
lemma lintegral_sq_le_of_eLpNorm_two_le {E : Type*} [NormedAddCommGroup E]
    {F : Space → E} {B : ℝ≥0} (hB : eLpNorm F 2 volume ≤ B) :
    (∫⁻ z : Space, ENNReal.ofReal (‖F z‖ ^ 2)) ≤ ((B : ℝ≥0∞) ^ 2) := by
  have hlt : eLpNorm F 2 volume < ⊤ := hB.trans_lt ENNReal.coe_lt_top
  have hmeas : AEStronglyMeasurable F volume := aestronglyMeasurable_of_eLpNorm_lt_top hlt
  have heq : eLpNorm F 2 volume = (∫⁻ z : Space, ‖F z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp [eLpNorm'_eq_lintegral_eNorm]
  have hpow : (∫⁻ z : Space, ‖F z‖ₑ ^ (2 : ℝ)) ≤ (B : ℝ≥0∞) ^ (2 : ℝ) := by
    calc
      (∫⁻ z : Space, ‖F z‖ₑ ^ (2 : ℝ))
          = ((∫⁻ z : Space, ‖F z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      _ = (eLpNorm F 2 volume) ^ (2 : ℝ) := by rw [← heq]
      _ ≤ (B : ℝ≥0∞) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hB (by norm_num)
  calc
    (∫⁻ z : Space, ENNReal.ofReal (‖F z‖ ^ 2))
        = ∫⁻ z : Space, ‖F z‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun z => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          norm_cast
    _ ≤ (B : ℝ≥0∞) ^ (2 : ℝ) := hpow
    _ = (B : ℝ≥0∞) ^ 2 := by norm_cast

/-- Elementary 3D Sobolev `H³(ℝ³) ↪ L^∞(ℝ³)` bound proved via three applications of 1D FTC. -/
lemma pointwise_bound_of_iteratedFDeriv_L2 {g : Space → Space} (hg : ContDiff ℝ ∞ g)
    (B : Fin 4 → ℝ≥0)
    (hB : ∀ k : Fin 4,
      (∫⁻ z : Space, ENNReal.ofReal (‖iteratedFDeriv ℝ (k : ℕ) g z‖ ^ 2)) ≤ ((B k : ℝ≥0∞) ^ 2))
    (x : Space) :
    ‖g x‖ ≤ ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      (1 + (B ⟨dxOrder b₀ b₁ b₂, by unfold dxOrder; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩ : ℝ) ^ 2) := by
  have step0 : ENNReal.ofReal ‖g x‖ ≤
      ∑ b₀ : Bool, ∫⁻ t₀ in Icc (0 : ℝ) 1,
        ENNReal.ofReal ‖dxOpt b₀ 0 g (x + t₀ • direction 0)‖ := by
    have h := ennorm_eval_zero_le_lintegral_Icc
      (φ := fun t₀ => g (x + t₀ • direction 0))
      (φ' := fun t₀ => dx g 0 (x + t₀ • direction 0))
      (hg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      ((contDiff_dx hg 0).continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      (fun t₀ => hasDerivAt_line_dx hg x 0 t₀)
    simpa [dxOpt, Fintype.sum_bool, add_comm] using h
  have step1 : ∀ (b₀ : Bool) (t₀ : ℝ),
      ENNReal.ofReal ‖dxOpt b₀ 0 g (x + t₀ • direction 0)‖ ≤
        ∑ b₁ : Bool, ∫⁻ t₁ in Icc (0 : ℝ) 1,
          ENNReal.ofReal ‖dxOpt b₁ 1 (dxOpt b₀ 0 g) (x + t₀ • direction 0 + t₁ • direction 1)‖ := by
    intro b₀ t₀
    let f₀ := dxOpt b₀ 0 g
    have hf₀ : ContDiff ℝ ∞ f₀ := contDiff_dxOpt hg b₀ 0
    have h := ennorm_eval_zero_le_lintegral_Icc
      (φ := fun t₁ => f₀ ((x + t₀ • direction 0) + t₁ • direction 1))
      (φ' := fun t₁ => dx f₀ 1 ((x + t₀ • direction 0) + t₁ • direction 1))
      (hf₀.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      ((contDiff_dx hf₀ 1).continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      (fun t₁ => hasDerivAt_line_dx hf₀ (x + t₀ • direction 0) 1 t₁)
    simpa [f₀, dxOpt, Fintype.sum_bool, add_comm] using h
  have step2 : ∀ (b₀ b₁ : Bool) (t₀ t₁ : ℝ),
      ENNReal.ofReal ‖dxOpt b₁ 1 (dxOpt b₀ 0 g) (x + t₀ • direction 0 + t₁ • direction 1)‖ ≤
        ∑ b₂ : Bool, ∫⁻ t₂ in Icc (0 : ℝ) 1,
          ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
            (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖ := by
    intro b₀ b₁ t₀ t₁
    let f₁ := dxOpt b₁ 1 (dxOpt b₀ 0 g)
    have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_dxOpt (contDiff_dxOpt hg b₀ 0) b₁ 1
    have h := ennorm_eval_zero_le_lintegral_Icc
      (φ := fun t₂ => f₁ ((x + t₀ • direction 0 + t₁ • direction 1) + t₂ • direction 2))
      (φ' := fun t₂ => dx f₁ 2 ((x + t₀ • direction 0 + t₁ • direction 1) + t₂ • direction 2))
      (hf₁.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      ((contDiff_dx hf₁ 2).continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      (fun t₂ => hasDerivAt_line_dx hf₁ (x + t₀ • direction 0 + t₁ • direction 1) 2 t₂)
    simpa [f₁, dxCube, dxOpt, Fintype.sum_bool, add_comm] using h
  have hterm : ∀ b₀ b₁ b₂ : Bool,
      (∫⁻ t₀ in Icc (0 : ℝ) 1, ∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
        ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
          (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖) ≤
      1 + ((B ⟨dxOrder b₀ b₁ b₂, by unfold dxOrder; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩ : ℝ≥0∞) ^ 2) := by
    intro b₀ b₁ b₂
    let k : Fin 4 := ⟨dxOrder b₀ b₁ b₂, by unfold dxOrder; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩
    calc
      (∫⁻ t₀ in Icc (0 : ℝ) 1, ∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
          ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
            (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖)
          ≤ 1 + ∫⁻ z : Space, ENNReal.ofReal (‖dxCube b₀ b₁ b₂ g z‖ ^ 2) :=
            triple_Icc_lintegral_le_one_add_sq (contDiff_dxCube hg b₀ b₁ b₂).continuous x
      _ ≤ 1 + ∫⁻ z : Space, ENNReal.ofReal (‖iteratedFDeriv ℝ (k : ℕ) g z‖ ^ 2) := by
            gcongr with z
            exact norm_dxCube_le_iteratedFDeriv hg b₀ b₁ b₂ z
      _ ≤ 1 + ((B k : ℝ≥0∞) ^ 2) := by
            gcongr
            exact hB k
  have hmeas2 : ∀ b₀ b₁ b₂ : Bool, Measurable (fun p : ℝ × ℝ =>
      ∫⁻ t₂ in Icc (0 : ℝ) 1,
        ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
          (x + p.1 • direction 0 + p.2 • direction 1 + t₂ • direction 2)‖) := by
    intro b₀ b₁ b₂
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
          (x + q.1.1 • direction 0 + q.1.2 • direction 1 + q.2 • direction 2)‖) :=
      ENNReal.continuous_ofReal.comp (((contDiff_dxCube hg b₀ b₁ b₂).continuous.comp
        (((continuous_const.add ((continuous_fst.comp continuous_fst).smul continuous_const)).add
          ((continuous_snd.comp continuous_fst).smul continuous_const)).add
          (continuous_snd.smul continuous_const))).norm)
    exact hc.measurable.lintegral_prod_right'
  have hpull : ∀ b₀ : Bool,
      (∫⁻ t₀ in Icc (0 : ℝ) 1,
        ∑ b₁ : Bool, ∫⁻ t₁ in Icc (0 : ℝ) 1,
          ∑ b₂ : Bool, ∫⁻ t₂ in Icc (0 : ℝ) 1,
            ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
              (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖) =
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        ∫⁻ t₀ in Icc (0 : ℝ) 1, ∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
          ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
            (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖ := by
    intro b₀
    simp only [Fintype.sum_bool]
    have h_inner : ∀ (b₁ : Bool) (t₀ : ℝ),
        (∫⁻ t₁ in Icc (0 : ℝ) 1,
          ((∫⁻ t₂ in Icc (0 : ℝ) 1,
              ENNReal.ofReal ‖dxCube b₀ b₁ true g
                (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖) +
           (∫⁻ t₂ in Icc (0 : ℝ) 1,
              ENNReal.ofReal ‖dxCube b₀ b₁ false g
                (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖))) =
        (∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
            ENNReal.ofReal ‖dxCube b₀ b₁ true g
              (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖) +
        (∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
            ENNReal.ofReal ‖dxCube b₀ b₁ false g
              (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖) := by
      intro b₁ t₀
      exact lintegral_add_left ((hmeas2 b₀ b₁ true).comp (measurable_const.prodMk measurable_id)) _
    simp_rw [h_inner]
    let G : Bool → Bool → ℝ → ℝ≥0∞ := fun b₁ b₂ t₀ =>
      ∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
        ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
          (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖
    have hmeas1 : ∀ b₁ b₂ : Bool, Measurable (G b₁ b₂) :=
      fun b₁ b₂ => (hmeas2 b₀ b₁ b₂).lintegral_prod_right'
    have h12 : Measurable (fun t₀ : ℝ => G true true t₀ + G true false t₀) :=
      (hmeas1 true true).add (hmeas1 true false)
    change (∫⁻ t₀ in Icc (0 : ℝ) 1,
        ((G true true t₀ + G true false t₀) + (G false true t₀ + G false false t₀))) =
      ((∫⁻ t₀ in Icc (0 : ℝ) 1, G true true t₀) + (∫⁻ t₀ in Icc (0 : ℝ) 1, G true false t₀)) +
      ((∫⁻ t₀ in Icc (0 : ℝ) 1, G false true t₀) + (∫⁻ t₀ in Icc (0 : ℝ) 1, G false false t₀))
    rw [lintegral_add_left h12,
        lintegral_add_left (hmeas1 true true),
        lintegral_add_left (hmeas1 false true)]
  have htotal : ENNReal.ofReal ‖g x‖ ≤
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        (1 + ((B ⟨dxOrder b₀ b₁ b₂, by unfold dxOrder; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩ : ℝ≥0∞) ^ 2)) := by
    calc
      ENNReal.ofReal ‖g x‖
          ≤ ∑ b₀ : Bool, ∫⁻ t₀ in Icc (0 : ℝ) 1,
              (∑ b₁ : Bool, ∫⁻ t₁ in Icc (0 : ℝ) 1,
                (∑ b₂ : Bool, ∫⁻ t₂ in Icc (0 : ℝ) 1,
                  ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
                    (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖)) := by
            refine step0.trans (Finset.sum_le_sum fun b₀ _ => lintegral_mono fun t₀ => ?_)
            refine (step1 b₀ t₀).trans (Finset.sum_le_sum fun b₁ _ => lintegral_mono fun t₁ => ?_)
            exact step2 b₀ b₁ t₀ t₁
      _ = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
            (∫⁻ t₀ in Icc (0 : ℝ) 1, ∫⁻ t₁ in Icc (0 : ℝ) 1, ∫⁻ t₂ in Icc (0 : ℝ) 1,
              ENNReal.ofReal ‖dxCube b₀ b₁ b₂ g
                (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)‖) :=
            Finset.sum_congr rfl fun b₀ _ => hpull b₀
      _ ≤ ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
            (1 + ((B ⟨dxOrder b₀ b₁ b₂, by unfold dxOrder; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩ : ℝ≥0∞) ^ 2)) :=
            Finset.sum_le_sum fun b₀ _ => Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ =>
              hterm b₀ b₁ b₂
  have hrhs : (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      (1 + ((B ⟨dxOrder b₀ b₁ b₂, by unfold dxOrder; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩ : ℝ≥0∞) ^ 2))) =
      ENNReal.ofReal (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        (1 + (B ⟨dxOrder b₀ b₁ b₂, by unfold dxOrder; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩ : ℝ) ^ 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [hrhs] at htotal
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)).mp htotal

/-- Uniform `L^∞` and `L³` bounds and `L³` integrability on any compact `[0, t] ⊆ [0, T)`
for a `ClassicalFlow` on `[0, T)`. -/
lemma ClassicalFlow.uniform_bounds_on_Icc {u : Velocity} {p : Pressure} {T t : ℝ}
    (_ht0 : 0 ≤ t) (htT : t < T) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    ∃ (M_inf M_cube : ℝ), 0 ≤ M_inf ∧ 0 ≤ M_cube ∧
      ∀ s ∈ Icc 0 t,
        (∀ x : Space, ‖u s x‖ ≤ M_inf) ∧
        Integrable (fun x : Space => ‖u s x‖ ^ 3) volume ∧
        cubeMass (u s) univ ≤ M_cube := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt htT⟩
  have h_energy : ∀ k : Fin 4, ∃ B : ℝ≥0, ∀ s ∈ Icc 0 t,
      eLpNorm (fun x : Space =>
        iteratedFDerivWithin ℝ (k : ℕ) (Function.uncurry u) (Ico 0 T ×ˢ univ) (s, x)) 2 volume ≤ B :=
    fun k => hFlow.u_energy (Icc 0 t) isCompact_Icc hsub (k : ℕ)
  choose B hB using h_energy
  let M_inf : ℝ := ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
    (1 + (B ⟨dxOrder b₀ b₁ b₂, by unfold dxOrder; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩ : ℝ) ^ 2)
  have hM_inf_nonneg : 0 ≤ M_inf :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  let M_cube : ℝ := M_inf * (B 0 : ℝ) ^ 2
  refine ⟨M_inf, M_cube, hM_inf_nonneg, by positivity, fun s hs => ?_⟩
  have hs' : s ∈ Ico 0 T := hsub hs
  have hsmooth_s : ContDiff ℝ ∞ (u s) := hFlow.contDiff_slice_Ico hs'
  have hL2_s : ∀ k : Fin 4,
      (∫⁻ z : Space, ENNReal.ofReal (‖iteratedFDeriv ℝ (k : ℕ) (u s) z‖ ^ 2)) ≤ ((B k : ℝ≥0∞) ^ 2) := by
    intro k
    calc
      (∫⁻ z : Space, ENNReal.ofReal (‖iteratedFDeriv ℝ (k : ℕ) (u s) z‖ ^ 2))
          ≤ ∫⁻ z : Space, ENNReal.ofReal
              (‖iteratedFDerivWithin ℝ (k : ℕ) (Function.uncurry u) (Ico 0 T ×ˢ univ) (s, z)‖ ^ 2) := by
            refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (hFlow.norm_iteratedFDeriv_slice_le_Ico hs' (k : ℕ) z) 2
      _ ≤ (B k : ℝ≥0∞) ^ 2 := lintegral_sq_le_of_eLpNorm_two_le (hB k s hs)
  have h_sup : ∀ x : Space, ‖u s x‖ ≤ M_inf :=
    pointwise_bound_of_iteratedFDeriv_L2 hsmooth_s B hL2_s
  have h_sq_lint : (∫⁻ z : Space, ENNReal.ofReal (‖u s z‖ ^ 2)) ≤ ((B 0 : ℝ≥0∞) ^ 2) := by
    simpa [norm_iteratedFDeriv_zero] using hL2_s 0
  have h_sq_int : Integrable (fun x : Space => ‖u s x‖ ^ 2) volume := by
    have hmeas : AEStronglyMeasurable (u s) volume := hsmooth_s.continuous.aestronglyMeasurable
    rw [← memLp_two_iff_integrable_sq_norm hmeas, memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas, eLpNorm'_eq_lintegral_eNorm]
    have h1 : (∫⁻ z : Space, ‖u s z‖ₑ ^ (2 : ℝ)) < ⊤ := by
      have heq : (∫⁻ z : Space, ‖u s z‖ₑ ^ (2 : ℝ)) = ∫⁻ z : Space, ENNReal.ofReal (‖u s z‖ ^ 2) := by
        refine lintegral_congr fun z => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        norm_cast
      rw [heq]
      exact h_sq_lint.trans_lt (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h1.ne
  have h_sq_le : (∫ x : Space, ‖u s x‖ ^ 2) ≤ (B 0 : ℝ) ^ 2 := by
    have h1 : ENNReal.ofReal (∫ x : Space, ‖u s x‖ ^ 2) ≤ ENNReal.ofReal ((B 0 : ℝ) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal h_sq_int (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      exact h_sq_lint
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h1
  have h_cube_int : Integrable (fun x : Space => ‖u s x‖ ^ 3) volume := by
    refine (h_sq_int.const_mul M_inf).mono'
      (hsmooth_s.continuous.norm.pow 3).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      ‖u s x‖ ^ 3 = ‖u s x‖ * ‖u s x‖ ^ 2 := by ring
      _ ≤ M_inf * ‖u s x‖ ^ 2 := mul_le_mul_of_nonneg_right (h_sup x) (sq_nonneg _)
  have h_cube_le : cubeMass (u s) univ ≤ M_cube := by
    unfold cubeMass
    rw [Measure.restrict_univ]
    calc
      (∫ x : Space, ‖u s x‖ ^ 3)
          ≤ ∫ x : Space, M_inf * ‖u s x‖ ^ 2 := by
            refine integral_mono h_cube_int (h_sq_int.const_mul M_inf) fun x => ?_
            calc
              ‖u s x‖ ^ 3 = ‖u s x‖ * ‖u s x‖ ^ 2 := by ring
              _ ≤ M_inf * ‖u s x‖ ^ 2 := mul_le_mul_of_nonneg_right (h_sup x) (sq_nonneg _)
      _ = M_inf * ∫ x : Space, ‖u s x‖ ^ 2 := integral_const_mul _ _
      _ ≤ M_inf * (B 0 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_sq_le hM_inf_nonneg
  exact ⟨h_sup, h_cube_int, h_cube_le⟩

end ClassicalFlowEstimates

section RunningSupremumEstimates

/-- `slowLog s ≥ 1` for all `s ≥ 0`. -/
lemma one_le_slowLog {s : ℝ} (hs : 0 ≤ s) : 1 ≤ slowLog s := by
  unfold slowLog
  have h1 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) + s := le_add_of_nonneg_right hs
  have h2 : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + s) := by
    calc
      Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp (Real.exp 1) + s) := Real.log_le_log (Real.exp_pos _) h1
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log (Real.exp (Real.exp 1) + s)) := Real.log_le_log (Real.exp_pos 1) h2

lemma slowLog_pos {s : ℝ} (hs : 0 ≤ s) : 0 < slowLog s :=
  zero_lt_one.trans_le (one_le_slowLog hs)

/-- Monotonicity of `slowLog` on `[0, ∞)`. -/
lemma slowLog_mono {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) : slowLog s₁ ≤ slowLog s₂ := by
  unfold slowLog
  have hp1 : 0 < Real.exp (Real.exp 1) + s₁ := add_pos_of_pos_of_nonneg (Real.exp_pos _) hs₁
  have h1 : Real.log (Real.exp (Real.exp 1) + s₁) ≤ Real.log (Real.exp (Real.exp 1) + s₂) :=
    Real.log_le_log hp1 (add_le_add_right h _)
  have hp2 : 0 < Real.log (Real.exp (Real.exp 1) + s₁) := by
    refine (Real.exp_pos 1).trans_le ?_
    calc
      Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp (Real.exp 1) + s₁) :=
        Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hs₁)
  exact Real.log_le_log hp2 h1

lemma continuous_slowLog_norm {v : Space → Space} (hv : Continuous v) :
    Continuous (fun x : Space => slowLog ‖v x‖) := by
  unfold slowLog
  have hc1 : Continuous (fun x : Space => Real.exp (Real.exp 1) + ‖v x‖) :=
    continuous_const.add hv.norm
  have hc2 : Continuous (fun x : Space => Real.log (Real.exp (Real.exp 1) + ‖v x‖)) :=
    hc1.log fun x => (add_pos_of_pos_of_nonneg (Real.exp_pos _) (norm_nonneg _)).ne'
  refine hc2.log fun x => ?_
  refine (lt_of_lt_of_le (Real.exp_pos 1) ?_).ne'
  calc
    Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
    _ ≤ Real.log (Real.exp (Real.exp 1) + ‖v x‖) :=
      Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (norm_nonneg _))

/-- Double-logarithmic bound corresponding to applying `Λ = slowLog` to Theorem 5.1 on `[T/2, t]`:
with `D = max C₀ 1`, if `(T / 2)^(1/2) * y ≤ doubleExp C₀ A` and `A ≥ 2`, `y ≥ 0`,
then `slowLog y ≤ C_T * A ^ D` for a constant `C_T > 1` depending only on `C₀` and `T`. -/
lemma slowLog_le_const_mul_rpow {C₀ T : ℝ} (hC₀ : 0 < C₀) (hT : 0 < T) :
    ∃ C_T : ℝ, 1 < C_T ∧ ∀ {A y : ℝ}, 2 ≤ A → 0 ≤ y →
      (T / 2) ^ ((1 : ℝ) / 2) * y ≤ doubleExp C₀ A →
      slowLog y ≤ C_T * A ^ (max C₀ 1) := by
  let D : ℝ := max C₀ 1
  let K_T : ℝ := max 1 (((T / 2) ^ ((1 : ℝ) / 2))⁻¹)
  let L_T : ℝ := Real.log ((Real.exp (Real.exp 1) + 1) * K_T) + 1
  let C_T : ℝ := Real.log L_T + C₀ + 1
  have hK_ge : 1 ≤ K_T := le_max_left _ _
  have h_prod_gt : 1 < (Real.exp (Real.exp 1) + 1) * K_T := by
    have he : 1 < Real.exp (Real.exp 1) + 1 := by linarith [Real.exp_pos (Real.exp 1)]
    nlinarith
  have hL_gt : 1 < L_T := by
    unfold L_T
    linarith [Real.log_pos h_prod_gt]
  have hCT_gt : 1 < C_T := by
    unfold C_T
    linarith [Real.log_pos hL_gt]
  refine ⟨C_T, hCT_gt, fun {A y} hA hy hbound => ?_⟩
  have hThalf_pos : 0 < (T / 2) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hy_le : y ≤ K_T * doubleExp C₀ A := by
    have h1 : y ≤ ((T / 2) ^ ((1 : ℝ) / 2))⁻¹ * doubleExp C₀ A := by
      calc
        y = ((T / 2) ^ ((1 : ℝ) / 2))⁻¹ * ((T / 2) ^ ((1 : ℝ) / 2) * y) := by
              field_simp [hThalf_pos.ne']
        _ ≤ ((T / 2) ^ ((1 : ℝ) / 2))⁻¹ * doubleExp C₀ A :=
              mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hThalf_pos.le)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hslow1 : slowLog y ≤ slowLog (K_T * doubleExp C₀ A) := slowLog_mono hy hy_le
  let X : ℝ := Real.exp (C₀ * A ^ C₀)
  have hX_ge : 1 ≤ X := Real.one_le_exp (mul_nonneg hC₀.le (Real.rpow_nonneg (by linarith) _))
  have hexpX_ge : 1 ≤ Real.exp X := Real.one_le_exp (zero_le_one.trans hX_ge)
  have h_step1 : Real.exp (Real.exp 1) + K_T * Real.exp X ≤
      (Real.exp (Real.exp 1) + 1) * K_T * Real.exp X := by
    have hKX : 1 ≤ K_T * Real.exp X := one_le_mul_of_one_le_of_one_le hK_ge hexpX_ge
    nlinarith [Real.exp_pos (Real.exp 1)]
  have h_log1 : Real.log (Real.exp (Real.exp 1) + K_T * Real.exp X) ≤ L_T * X := by
    have hpos_lhs : 0 < Real.exp (Real.exp 1) + K_T * Real.exp X := by
      positivity
    calc
      Real.log (Real.exp (Real.exp 1) + K_T * Real.exp X)
          ≤ Real.log ((Real.exp (Real.exp 1) + 1) * K_T * Real.exp X) :=
            Real.log_le_log hpos_lhs h_step1
      _ = Real.log ((Real.exp (Real.exp 1) + 1) * K_T) + Real.log (Real.exp X) :=
            Real.log_mul (by positivity) (Real.exp_pos X).ne'
      _ = (L_T - 1) + X := by simp [L_T]
      _ ≤ (L_T - 1) * X + X := by nlinarith [hL_gt, hX_ge]
      _ = L_T * X := by ring
  have h_log2 : slowLog (K_T * doubleExp C₀ A) ≤ Real.log L_T + C₀ * A ^ C₀ := by
    unfold slowLog doubleExp
    have hpos_in : 0 < Real.log (Real.exp (Real.exp 1) + K_T * Real.exp X) := by
      refine (Real.exp_pos 1).trans_le ?_
      calc
        Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp (Real.exp 1) + K_T * Real.exp X) :=
          Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (by positivity))
    calc
      Real.log (Real.log (Real.exp (Real.exp 1) + K_T * Real.exp X))
          ≤ Real.log (L_T * X) := Real.log_le_log hpos_in h_log1
      _ = Real.log L_T + Real.log X := Real.log_mul (by linarith) (Real.exp_pos _).ne'
      _ = Real.log L_T + C₀ * A ^ C₀ := by simp [X]
  have hA1 : 1 ≤ A := by linarith
  have hAD1 : 1 ≤ A ^ D := Real.one_le_rpow hA1 (by positivity)
  have hAC_le : A ^ C₀ ≤ A ^ D := Real.rpow_le_rpow_of_exponent_le hA1 (le_max_left _ _)
  calc
    slowLog y ≤ slowLog (K_T * doubleExp C₀ A) := hslow1
    _ ≤ Real.log L_T + C₀ * A ^ C₀ := h_log2
    _ ≤ Real.log L_T * A ^ D + C₀ * A ^ D + 1 * A ^ D := by
          nlinarith [Real.log_pos hL_gt, hAD1, hAC_le]
    _ = C_T * A ^ D := by unfold C_T; ring

/-- The spatial Orlicz integrand `‖v x‖³ / slowLog(‖v x‖)^θ`. -/
def orliczIntegrand (v : Space → Space) (θ : ℝ) (x : Space) : ℝ :=
  ‖v x‖ ^ 3 / slowLog ‖v x‖ ^ θ

lemma orliczIntegrand_nonneg (v : Space → Space) (θ : ℝ) (x : Space) :
    0 ≤ orliczIntegrand v θ x :=
  div_nonneg (pow_nonneg (norm_nonneg _) 3)
    (Real.rpow_nonneg (slowLog_pos (norm_nonneg _)).le _)

lemma orliczIntegrand_le_cube (v : Space → Space) {θ : ℝ} (hθ : 0 ≤ θ) (x : Space) :
    orliczIntegrand v θ x ≤ ‖v x‖ ^ 3 := by
  unfold orliczIntegrand
  exact div_le_self (pow_nonneg (norm_nonneg _) 3)
    (Real.one_le_rpow (one_le_slowLog (norm_nonneg _)) hθ)

/-- Integrability of `orliczIntegrand (u s) θ` on `Space` for every slice `s ∈ [0, T)` of a
`ClassicalFlow`. -/
lemma ClassicalFlow.integrable_orliczIntegrand {u : Velocity} {p : Pressure} {T s θ : ℝ}
    (hs : s ∈ Ico 0 T) (hθ : 0 ≤ θ) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    Integrable (orliczIntegrand (u s) θ) volume := by
  obtain ⟨_, _, _, _, hbounds⟩ := hFlow.uniform_bounds_on_Icc hs.1 hs.2
  have hcube_int : Integrable (fun x : Space => ‖u s x‖ ^ 3) volume :=
    (hbounds s ⟨hs.1, le_rfl⟩).2.1
  have hsmooth : ContDiff ℝ ∞ (u s) := hFlow.contDiff_slice_Ico hs
  have hcont_denom : Continuous (fun x : Space => slowLog ‖u s x‖ ^ θ) :=
    (continuous_slowLog_norm hsmooth.continuous).rpow_const fun x =>
      Or.inl (slowLog_pos (norm_nonneg _)).ne'
  have hcont : Continuous (orliczIntegrand (u s) θ) :=
    (hsmooth.continuous.norm.pow 3).div hcont_denom fun x =>
      (Real.rpow_pos_of_pos (slowLog_pos (norm_nonneg _)) θ).ne'
  refine hcube_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (orliczIntegrand_nonneg (u s) θ x)]
  exact orliczIntegrand_le_cube (u s) hθ x

/-- Real Bochner Orlicz integral at time `s`. -/
def orliczIntegral (u : Velocity) (θ s : ℝ) : ℝ :=
  ∫ x : Space, orliczIntegrand (u s) θ x

lemma ClassicalFlow.orliczIntegral_nonneg {u : Velocity} {p : Pressure} {T s θ : ℝ}
    (hs : s ∈ Ico 0 T) (hθ : 0 ≤ θ) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    0 ≤ orliczIntegral u θ s := by
  have _hint : Integrable (orliczIntegrand (u s) θ) volume :=
    hFlow.integrable_orliczIntegrand hs hθ
  exact integral_nonneg (orliczIntegrand_nonneg (u s) θ)

lemma ClassicalFlow.orliczIntegral_le_cubeMass {u : Velocity} {p : Pressure} {T s θ : ℝ}
    (hs : s ∈ Ico 0 T) (hθ : 0 ≤ θ) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    orliczIntegral u θ s ≤ cubeMass (u s) univ := by
  obtain ⟨_, _, _, _, hbounds⟩ := hFlow.uniform_bounds_on_Icc hs.1 hs.2
  have hcube_int : Integrable (fun x : Space => ‖u s x‖ ^ 3) volume :=
    (hbounds s ⟨hs.1, le_rfl⟩).2.1
  unfold orliczIntegral cubeMass
  rw [Measure.restrict_univ]
  exact integral_mono (hFlow.integrable_orliczIntegrand hs hθ) hcube_int
    (orliczIntegrand_le_cube (u s) hθ)

/-- Set of spatial `L^∞` values `{‖v x‖ | x : Space}` and its supremum `supNorm v`,
always paired with explicit `Nonempty` and `BddAbove` lemmas. -/
def supNormSet (v : Space → Space) : Set ℝ := Set.range (fun x : Space => ‖v x‖)

lemma supNormSet_nonempty (v : Space → Space) : (supNormSet v).Nonempty :=
  ⟨‖v 0‖, 0, rfl⟩

lemma ClassicalFlow.supNormSet_bddAbove {u : Velocity} {p : Pressure} {T s : ℝ}
    (hs : s ∈ Ico 0 T) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    BddAbove (supNormSet (u s)) := by
  obtain ⟨M_inf, _, _, _, hbounds⟩ := hFlow.uniform_bounds_on_Icc hs.1 hs.2
  refine ⟨M_inf, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (hbounds s ⟨hs.1, le_rfl⟩).1 x

def supNorm (v : Space → Space) : ℝ := sSup (supNormSet v)

lemma norm_le_supNorm {v : Space → Space} (hbdd : BddAbove (supNormSet v)) (x : Space) :
    ‖v x‖ ≤ supNorm v :=
  le_csSup hbdd ⟨x, rfl⟩

lemma supNorm_nonneg {v : Space → Space} (hbdd : BddAbove (supNormSet v)) :
    0 ≤ supNorm v :=
  (norm_nonneg (v 0)).trans (norm_le_supNorm hbdd 0)

lemma supNorm_le {v : Space → Space} {B : ℝ} (h : ∀ x : Space, ‖v x‖ ≤ B) :
    supNorm v ≤ B :=
  csSup_le (supNormSet_nonempty v) (by rintro _ ⟨x, rfl⟩; exact h x)

/-- Running `L³` supremum set `{‖u(s)‖₃ | s ∈ [0, t]}` and `A(t) = 2 + sup_{0 ≤ s ≤ t} ‖u(s)‖₃`. -/
def runningASet (u : Velocity) (t : ℝ) : Set ℝ :=
  (fun s : ℝ => (cubeMass (u s) univ) ^ ((1 : ℝ) / 3)) '' Icc 0 t

lemma runningASet_nonempty (u : Velocity) {t : ℝ} (ht : 0 ≤ t) :
    (runningASet u t).Nonempty :=
  ⟨_, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩

lemma ClassicalFlow.runningASet_bddAbove {u : Velocity} {p : Pressure} {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t < T) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    BddAbove (runningASet u t) := by
  obtain ⟨_, M_cube, _, hMcube_nn, hbounds⟩ := hFlow.uniform_bounds_on_Icc ht0 htT
  refine ⟨M_cube ^ ((1 : ℝ) / 3), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hcm_nn : 0 ≤ cubeMass (u s) univ :=
    setIntegral_nonneg MeasurableSet.univ fun _ _ => pow_nonneg (norm_nonneg _) 3
  exact Real.rpow_le_rpow hcm_nn (hbounds s hs).2.2 (by positivity)

def runningA (u : Velocity) (t : ℝ) : ℝ :=
  2 + sSup (runningASet u t)

lemma ClassicalFlow.two_le_runningA {u : Velocity} {p : Pressure} {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t < T) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    2 ≤ runningA u t := by
  have h0_mem : (cubeMass (u 0) univ) ^ ((1 : ℝ) / 3) ∈ runningASet u t :=
    ⟨0, ⟨le_rfl, ht0⟩, rfl⟩
  have h0_nn : 0 ≤ (cubeMass (u 0) univ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (setIntegral_nonneg MeasurableSet.univ fun _ _ => pow_nonneg (norm_nonneg _) 3) _
  have hsup_nn : 0 ≤ sSup (runningASet u t) :=
    h0_nn.trans (le_csSup (hFlow.runningASet_bddAbove ht0 htT) h0_mem)
  unfold runningA
  linarith

lemma ClassicalFlow.critical_runningA {u : Velocity} {p : Pressure} {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t < T) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    critical u univ (Icc 0 t) (runningA u t) := by
  obtain ⟨_, _, _, _, hbounds⟩ := hFlow.uniform_bounds_on_Icc ht0 htT
  have hbdd := hFlow.runningASet_bddAbove ht0 htT
  intro s hs
  refine ⟨(hbounds s hs).2.1.integrableOn, ?_⟩
  have hcm_nn : 0 ≤ cubeMass (u s) univ :=
    setIntegral_nonneg MeasurableSet.univ fun _ _ => pow_nonneg (norm_nonneg _) 3
  have h_le_A : (cubeMass (u s) univ) ^ ((1 : ℝ) / 3) ≤ runningA u t := by
    have h_le_sup : (cubeMass (u s) univ) ^ ((1 : ℝ) / 3) ≤ sSup (runningASet u t) :=
      le_csSup hbdd ⟨s, hs, rfl⟩
    unfold runningA
    linarith
  calc
    cubeMass (u s) univ
        = ((cubeMass (u s) univ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hcm_nn]
          norm_num
    _ ≤ (runningA u t) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (Real.rpow_nonneg hcm_nn _) h_le_A 3

/-- Running Orlicz supremum set `{I_θ(s) | s ∈ [0, t]}` and `J(t) = 1 + sup_{0 ≤ s ≤ t} I_θ(s)`. -/
def runningJSet (u : Velocity) (θ t : ℝ) : Set ℝ :=
  (orliczIntegral u θ) '' Icc 0 t

lemma runningJSet_nonempty (u : Velocity) (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (runningJSet u θ t).Nonempty :=
  ⟨_, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩

lemma ClassicalFlow.runningJSet_bddAbove {u : Velocity} {p : Pressure} {T θ t : ℝ}
    (hθ : 0 ≤ θ) (ht0 : 0 ≤ t) (htT : t < T) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    BddAbove (runningJSet u θ t) := by
  obtain ⟨_, M_cube, _, _, hbounds⟩ := hFlow.uniform_bounds_on_Icc ht0 htT
  refine ⟨M_cube, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (hFlow.orliczIntegral_le_cubeMass ⟨hs.1, hs.2.trans_lt htT⟩ hθ).trans (hbounds s hs).2.2

def runningJ (u : Velocity) (θ t : ℝ) : ℝ :=
  1 + sSup (runningJSet u θ t)

lemma ClassicalFlow.one_le_runningJ {u : Velocity} {p : Pressure} {T θ t : ℝ}
    (hθ : 0 ≤ θ) (ht0 : 0 ≤ t) (htT : t < T) (hFlow : ClassicalFlow u p (Ico 0 T)) :
    1 ≤ runningJ u θ t := by
  have h0_Ico : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht0.trans_lt htT⟩
  have h0_mem : orliczIntegral u θ 0 ∈ runningJSet u θ t := ⟨0, ⟨le_rfl, ht0⟩, rfl⟩
  have hsup_nn : 0 ≤ sSup (runningJSet u θ t) :=
    (hFlow.orliczIntegral_nonneg h0_Ico hθ).trans
      (le_csSup (hFlow.runningJSet_bddAbove hθ ht0 htT) h0_mem)
  unfold runningJ
  linarith

/-- Running supremum inequality 1 from Corollary 5.2:
for `t ∈ [T/2, T)`, `slowLog (supNorm (u s)) ≤ C_T * A(t)^D` on `[T/2, t]` and
`A(t)³ ≤ C₁ * J(t) * A(t)^(D * θ)`. -/
lemma running_supremum_first_bound
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hGB₀ : ∀ T' A : ℝ, 0 < T' → 2 ≤ A →
      ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Icc 0 T') →
      critical u univ (Icc 0 T') A →
      ∀ s ∈ Ioc 0 T', ∀ x : Space, s ^ (((1 : ℝ) + (0 : ℕ)) / 2) * jet u 0 s x ≤ doubleExp C₀ A)
    {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) {u : Velocity} {p : Pressure}
    (hFlow : ClassicalFlow u p (Ico 0 T)) :
    let D := max C₀ 1
    ∃ (C_T C₁ : ℝ), 1 < C_T ∧ 1 < C₁ ∧
      ∀ t ∈ Ico (T / 2) T,
        (∀ s ∈ Icc (T / 2) t, slowLog (supNorm (u s)) ≤ C_T * (runningA u t) ^ D) ∧
        (runningA u t) ^ 3 ≤ C₁ * runningJ u θ t * (runningA u t) ^ (D * θ) := by
  intro D
  obtain ⟨C_T, hCT_gt, hCT_bound⟩ := slowLog_le_const_mul_rpow hC₀ hT
  obtain ⟨_, M_half, _, hMhalf_nn, hbounds_half⟩ :=
    hFlow.uniform_bounds_on_Icc (by linarith : 0 ≤ T / 2) (by linarith : T / 2 < T)
  let K₁ : ℝ := M_half + C_T ^ θ + 1
  have hK₁_gt : 1 < K₁ := by
    unfold K₁
    have hCT_pow : 1 < C_T ^ θ := Real.one_lt_rpow hCT_gt hθ
    linarith
  let C₁ : ℝ := 27 * K₁
  refine ⟨C_T, C₁, hCT_gt, by linarith, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith [ht.1]
  have hA_ge : 2 ≤ runningA u t := hFlow.two_le_runningA ht0.le ht.2
  have hFlow_t : ClassicalFlow u p (Icc 0 t) := hFlow.restrict_Icc le_rfl ht0 ht.2
  have hCrit_t : critical u univ (Icc 0 t) (runningA u t) := hFlow.critical_runningA ht0.le ht.2
  have h_sup_bound : ∀ s ∈ Icc (T / 2) t, slowLog (supNorm (u s)) ≤ C_T * (runningA u t) ^ D := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs_Ico : s ∈ Ico 0 T := ⟨hs_pos.le, hs.2.trans_lt ht.2⟩
    have hbdd_s : BddAbove (supNormSet (u s)) := hFlow.supNormSet_bddAbove hs_Ico
    have hThalf_pos : 0 < (T / 2) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
    have h_pt : ∀ x : Space, ‖u s x‖ ≤ ((T / 2) ^ ((1 : ℝ) / 2))⁻¹ * doubleExp C₀ (runningA u t) := by
      intro x
      have hgb := hGB₀ t (runningA u t) ht0 hA_ge u p hFlow_t hCrit_t s ⟨hs_pos, hs.2⟩ x
      have hjet : s ^ (((1 : ℝ) + (0 : ℕ)) / 2) * jet u 0 s x = s ^ ((1 : ℝ) / 2) * ‖u s x‖ := by
        simp [jet, norm_iteratedFDeriv_zero]
      rw [hjet] at hgb
      have hs_rpow : (T / 2) ^ ((1 : ℝ) / 2) ≤ s ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by linarith) hs.1 (by positivity)
      have h1 : (T / 2) ^ ((1 : ℝ) / 2) * ‖u s x‖ ≤ doubleExp C₀ (runningA u t) :=
        (mul_le_mul_of_nonneg_right hs_rpow (norm_nonneg _)).trans hgb
      calc
        ‖u s x‖ = ((T / 2) ^ ((1 : ℝ) / 2))⁻¹ * ((T / 2) ^ ((1 : ℝ) / 2) * ‖u s x‖) := by
              field_simp [hThalf_pos.ne']
        _ ≤ ((T / 2) ^ ((1 : ℝ) / 2))⁻¹ * doubleExp C₀ (runningA u t) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hThalf_pos.le)
    have h_sup_le : (T / 2) ^ ((1 : ℝ) / 2) * supNorm (u s) ≤ doubleExp C₀ (runningA u t) := by
      have h1 : supNorm (u s) ≤ ((T / 2) ^ ((1 : ℝ) / 2))⁻¹ * doubleExp C₀ (runningA u t) :=
        supNorm_le h_pt
      calc
        (T / 2) ^ ((1 : ℝ) / 2) * supNorm (u s)
            ≤ (T / 2) ^ ((1 : ℝ) / 2) * (((T / 2) ^ ((1 : ℝ) / 2))⁻¹ * doubleExp C₀ (runningA u t)) :=
              mul_le_mul_of_nonneg_left h1 hThalf_pos.le
        _ = doubleExp C₀ (runningA u t) := by field_simp [hThalf_pos.ne']
    exact hCT_bound hA_ge (supNorm_nonneg hbdd_s) h_sup_le
  refine ⟨h_sup_bound, ?_⟩
  let R : ℝ := K₁ * runningJ u θ t * (runningA u t) ^ (D * θ)
  have hJ_ge : 1 ≤ runningJ u θ t := hFlow.one_le_runningJ hθ.le ht0.le ht.2
  have hD_pos : 0 < D := lt_max_of_lt_left hC₀
  have hADθ_ge : 1 ≤ (runningA u t) ^ (D * θ) :=
    Real.one_le_rpow (by linarith) (mul_nonneg hD_pos.le hθ.le)
  have hR_ge : 1 ≤ R := by
    unfold R
    have h1 : 1 ≤ K₁ * runningJ u θ t := one_le_mul_of_one_le_of_one_le hK₁_gt.le hJ_ge
    exact one_le_mul_of_one_le_of_one_le h1 hADθ_ge
  have h_cm_le_R : ∀ s ∈ Icc 0 t, cubeMass (u s) univ ≤ R := by
    intro s hs
    by_cases hcase : s ≤ T / 2
    · have h1 : cubeMass (u s) univ ≤ M_half := (hbounds_half s ⟨hs.1, hcase⟩).2.2
      have h2 : M_half ≤ K₁ := by
        unfold K₁
        have : 0 ≤ C_T ^ θ := Real.rpow_nonneg (by linarith) _
        linarith
      have h3 : K₁ ≤ R := by
        unfold R
        have hJA : 1 ≤ runningJ u θ t * (runningA u t) ^ (D * θ) :=
          one_le_mul_of_one_le_of_one_le hJ_ge hADθ_ge
        nlinarith
      exact h1.trans (h2.trans h3)
    · push Not at hcase
      have hs_Icc : s ∈ Icc (T / 2) t := ⟨hcase.le, hs.2⟩
      have hs_Ico : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hbdd_s : BddAbove (supNormSet (u s)) := hFlow.supNormSet_bddAbove hs_Ico
      obtain ⟨_, _, _, _, hbounds_t⟩ := hFlow.uniform_bounds_on_Icc ht0.le ht.2
      have hcube_int : Integrable (fun x : Space => ‖u s x‖ ^ 3) volume :=
        (hbounds_t s hs).2.1
      have horl_int : Integrable (orliczIntegrand (u s) θ) volume :=
        hFlow.integrable_orliczIntegrand hs_Ico hθ.le
      have hpt : ∀ x : Space,
          ‖u s x‖ ^ 3 ≤ (C_T ^ θ * (runningA u t) ^ (D * θ)) * orliczIntegrand (u s) θ x := by
        intro x
        have hlog_x : slowLog ‖u s x‖ ≤ C_T * (runningA u t) ^ D :=
          (slowLog_mono (norm_nonneg _) (norm_le_supNorm hbdd_s x)).trans (h_sup_bound s hs_Icc)
        have hpow_x : slowLog ‖u s x‖ ^ θ ≤ (C_T * (runningA u t) ^ D) ^ θ :=
          Real.rpow_le_rpow (slowLog_pos (norm_nonneg _)).le hlog_x hθ.le
        have hpow_eq : (C_T * (runningA u t) ^ D) ^ θ = C_T ^ θ * (runningA u t) ^ (D * θ) := by
          rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (by linarith) _),
            ← Real.rpow_mul (by linarith)]
        rw [hpow_eq] at hpow_x
        have hdenom_pos : 0 < slowLog ‖u s x‖ ^ θ :=
          Real.rpow_pos_of_pos (slowLog_pos (norm_nonneg _)) θ
        calc
          ‖u s x‖ ^ 3 = slowLog ‖u s x‖ ^ θ * orliczIntegrand (u s) θ x := by
                unfold orliczIntegrand
                field_simp [hdenom_pos.ne']
          _ ≤ (C_T ^ θ * (runningA u t) ^ (D * θ)) * orliczIntegrand (u s) θ x :=
                mul_le_mul_of_nonneg_right hpow_x (orliczIntegrand_nonneg (u s) θ x)
      have hint_le : cubeMass (u s) univ ≤
          (C_T ^ θ * (runningA u t) ^ (D * θ)) * orliczIntegral u θ s := by
        unfold cubeMass orliczIntegral
        rw [Measure.restrict_univ, ← integral_const_mul]
        exact integral_mono hcube_int (horl_int.const_mul _) hpt
      have horl_le_J : orliczIntegral u θ s ≤ runningJ u θ t := by
        have hle : orliczIntegral u θ s ≤ sSup (runningJSet u θ t) :=
          le_csSup (hFlow.runningJSet_bddAbove hθ.le ht0.le ht.2) ⟨s, hs, rfl⟩
        unfold runningJ
        linarith
      have hCT_le_K : C_T ^ θ ≤ K₁ := by
        unfold K₁
        linarith [hMhalf_nn]
      calc
        cubeMass (u s) univ
            ≤ (C_T ^ θ * (runningA u t) ^ (D * θ)) * orliczIntegral u θ s := hint_le
        _ ≤ (C_T ^ θ * (runningA u t) ^ (D * θ)) * runningJ u θ t :=
              mul_le_mul_of_nonneg_left horl_le_J (by positivity)
        _ = C_T ^ θ * (runningJ u θ t * (runningA u t) ^ (D * θ)) := by ring
        _ ≤ K₁ * (runningJ u θ t * (runningA u t) ^ (D * θ)) :=
              mul_le_mul_of_nonneg_right hCT_le_K (by positivity)
        _ = R := by unfold R; ring
  have hsupA_le : sSup (runningASet u t) ≤ R ^ ((1 : ℝ) / 3) := by
    refine csSup_le (runningASet_nonempty u ht0.le) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hcm_nn : 0 ≤ cubeMass (u s) univ :=
      setIntegral_nonneg MeasurableSet.univ fun _ _ => pow_nonneg (norm_nonneg _) 3
    exact Real.rpow_le_rpow hcm_nn (h_cm_le_R s hs) (by positivity)
  have hR13_ge : 1 ≤ R ^ ((1 : ℝ) / 3) := Real.one_le_rpow hR_ge (by positivity)
  have hA_le_3R : runningA u t ≤ 3 * R ^ ((1 : ℝ) / 3) := by
    unfold runningA
    linarith
  calc
    (runningA u t) ^ 3
        ≤ (3 * R ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (by linarith) hA_le_3R 3
    _ = 27 * ((R ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) := by ring
    _ = 27 * R := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ R)]
          norm_num
    _ = C₁ * runningJ u θ t * (runningA u t) ^ (D * θ) := by unfold C₁ R; ring

/-- Running supremum inequality 2 from Corollary 5.2:
if `orliczBlowup u univ T θ β` fails, then `J(t) ≤ C₂ * slowLog((T - t)⁻¹)^β` for all `t ∈ [0, T)`. -/
lemma runningJ_le_of_not_orliczBlowup
    {T θ β : ℝ} (hT : 0 < T) (hθ : 0 < θ) (hβ : 0 < β)
    {u : Velocity} {p : Pressure} (hFlow : ClassicalFlow u p (Ico 0 T))
    (hno : ¬ orliczBlowup u univ T θ β) :
    ∃ C₂ : ℝ, 1 < C₂ ∧ ∀ t ∈ Ico 0 T,
      runningJ u θ t ≤ C₂ * slowLog ((T - t)⁻¹) ^ β := by
  unfold orliczBlowup at hno
  push Not at hno
  rcases hno with ⟨M₀, δ₀, hδ₀, hle_lint⟩
  let t₁ : ℝ := max (T / 2) (T - δ₀ / 2)
  have ht₁_nn : 0 ≤ t₁ := le_trans (by linarith) (le_max_left _ _)
  have ht₁_lt : t₁ < T := max_lt (by linarith) (by linarith)
  obtain ⟨_, M_early, _, hMearly_nn, hbounds_early⟩ :=
    hFlow.uniform_bounds_on_Icc ht₁_nn ht₁_lt
  let M_pos : ℝ := max M₀ 1
  have hMpos_ge : 1 ≤ M_pos := le_max_right _ _
  let C₂ : ℝ := 1 + M_early + M_pos
  refine ⟨C₂, by linarith, fun t ht => ?_⟩
  have htime_ge_one : 1 ≤ slowLog ((T - t)⁻¹) ^ β :=
    Real.one_le_rpow (one_le_slowLog (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))) hβ.le
  have h_each : ∀ s ∈ Icc 0 t,
      orliczIntegral u θ s ≤ (M_early + M_pos) * slowLog ((T - t)⁻¹) ^ β := by
    intro s hs
    have hs_Ico : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    by_cases hscase : s ≤ t₁
    · have h1 : orliczIntegral u θ s ≤ cubeMass (u s) univ :=
        hFlow.orliczIntegral_le_cubeMass hs_Ico hθ.le
      have h2 : cubeMass (u s) univ ≤ M_early := (hbounds_early s ⟨hs.1, hscase⟩).2.2
      calc
        orliczIntegral u θ s ≤ M_early := h1.trans h2
        _ ≤ (M_early + M_pos) * 1 := by linarith
        _ ≤ (M_early + M_pos) * slowLog ((T - t)⁻¹) ^ β :=
              mul_le_mul_of_nonneg_left htime_ge_one (by linarith)
    · push Not at hscase
      have hs_Ioo : s ∈ Ioo (T - δ₀) T := by
        have hgt : T - δ₀ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hscase
        exact ⟨by linarith, hs_Ico.2⟩
      have hlint := hle_lint s hs_Ioo
      rw [Measure.restrict_univ] at hlint
      have horl_int : Integrable (orliczIntegrand (u s) θ) volume :=
        hFlow.integrable_orliczIntegrand hs_Ico hθ.le
      have hofReal_eq :
          (∫⁻ x : Space, ENNReal.ofReal (‖u s x‖ ^ 3 / slowLog ‖u s x‖ ^ θ)) =
            ENNReal.ofReal (orliczIntegral u θ s) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal horl_int
          (Eventually.of_forall (orliczIntegrand_nonneg (u s) θ))
      rw [hofReal_eq] at hlint
      have hlint' : ENNReal.ofReal (orliczIntegral u θ s) ≤
          ENNReal.ofReal (M_pos * slowLog ((T - s)⁻¹) ^ β) := by
        refine hlint.trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
        exact Real.rpow_nonneg (slowLog_pos (inv_nonneg.mpr (sub_nonneg.mpr hs_Ioo.2.le))).le _
      have horl_le_s : orliczIntegral u θ s ≤ M_pos * slowLog ((T - s)⁻¹) ^ β :=
        (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (by linarith)
            (Real.rpow_nonneg (slowLog_pos (inv_nonneg.mpr (sub_nonneg.mpr hs_Ioo.2.le))).le _))).mp hlint'
      have h_inv_mono : (T - s)⁻¹ ≤ (T - t)⁻¹ :=
        inv_anti₀ (sub_pos.mpr ht.2) (by linarith [hs.2])
      have h_log_mono : slowLog ((T - s)⁻¹) ^ β ≤ slowLog ((T - t)⁻¹) ^ β :=
        Real.rpow_le_rpow
          (slowLog_pos (inv_nonneg.mpr (sub_nonneg.mpr hs_Ioo.2.le))).le
          (slowLog_mono (inv_nonneg.mpr (sub_nonneg.mpr hs_Ioo.2.le)) h_inv_mono)
          hβ.le
      calc
        orliczIntegral u θ s
            ≤ M_pos * slowLog ((T - s)⁻¹) ^ β := horl_le_s
        _ ≤ M_pos * slowLog ((T - t)⁻¹) ^ β :=
              mul_le_mul_of_nonneg_left h_log_mono (by linarith)
        _ ≤ (M_early + M_pos) * slowLog ((T - t)⁻¹) ^ β :=
              mul_le_mul_of_nonneg_right (by linarith)
                (Real.rpow_nonneg (slowLog_pos (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))).le _)
  have hsup_le : sSup (runningJSet u θ t) ≤ (M_early + M_pos) * slowLog ((T - t)⁻¹) ^ β := by
    refine csSup_le (runningJSet_nonempty u θ ht.1) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact h_each s hs
  unfold runningJ C₂
  nlinarith [htime_ge_one, hsup_le]

/-- Combining the two running supremum inequalities at `θ = β = 1 / (2 D)` yields
`slowLog (supNorm (u t)) ≤ C₃ * slowLog((T - t)⁻¹)^(1/5)` for all `t ∈ [T/2, T)`. -/
lemma slowLog_supNorm_le_one_fifth
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hGB₀ : ∀ T' A : ℝ, 0 < T' → 2 ≤ A →
      ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Icc 0 T') →
      critical u univ (Icc 0 T') A →
      ∀ s ∈ Ioc 0 T', ∀ x : Space, s ^ (((1 : ℝ) + (0 : ℕ)) / 2) * jet u 0 s x ≤ doubleExp C₀ A)
    {T : ℝ} (hT : 0 < T) {u : Velocity} {p : Pressure}
    (hFlow : ClassicalFlow u p (Ico 0 T))
    (hno : ¬ orliczBlowup u univ T (1 / (2 * max C₀ 1)) (1 / (2 * max C₀ 1))) :
    ∃ C₃ : ℝ, 1 < C₃ ∧ ∀ t ∈ Ico (T / 2) T,
      slowLog (supNorm (u t)) ≤ C₃ * slowLog ((T - t)⁻¹) ^ ((1 : ℝ) / 5) := by
  let D : ℝ := max C₀ 1
  have hD_ge : 1 ≤ D := le_max_right _ _
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
  let θ : ℝ := 1 / (2 * D)
  have hθ_pos : 0 < θ := by positivity
  obtain ⟨C_T, C₁, hCT_gt, hC₁_gt, h1⟩ :=
    running_supremum_first_bound hC₀ hGB₀ hT hθ_pos hFlow
  obtain ⟨C₂, hC₂_gt, h2⟩ :=
    runningJ_le_of_not_orliczBlowup hT hθ_pos hθ_pos hFlow hno
  let C₃ : ℝ := C_T * (C₁ * C₂) ^ ((2 * D) / 5)
  have hC₃_gt : 1 < C₃ := by
    unfold C₃
    have hC12 : 1 < C₁ * C₂ := by nlinarith
    have hpow : 1 < (C₁ * C₂) ^ ((2 * D) / 5) := Real.one_lt_rpow hC12 (by positivity)
    nlinarith
  refine ⟨C₃, hC₃_gt, fun t ht => ?_⟩
  have ht_Ico : t ∈ Ico 0 T := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨hlog_sup, hA3⟩ := h1 t ht
  have hJ := h2 t ht_Ico
  set A := runningA u t
  set J := runningJ u θ t
  have hA_ge : 2 ≤ A := hFlow.two_le_runningA ht_Ico.1 ht_Ico.2
  have hA_pos : 0 < A := by linarith
  have hDθ : D * θ = (1 : ℝ) / 2 := by
    unfold θ
    field_simp [hD_pos.ne']
  have hA_split : (A ^ (3 : ℕ) : ℝ) = A ^ ((5 : ℝ) / 2) * A ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hA_pos]
    norm_num
  have hA52_le : A ^ ((5 : ℝ) / 2) ≤ (C₁ * C₂) * slowLog ((T - t)⁻¹) ^ θ := by
    rw [hDθ, hA_split] at hA3
    have hhalf_pos : 0 < A ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hA_pos _
    have hA52_J : A ^ ((5 : ℝ) / 2) ≤ C₁ * J :=
      le_of_mul_le_mul_right (by linarith) hhalf_pos
    calc
      A ^ ((5 : ℝ) / 2) ≤ C₁ * J := hA52_J
      _ ≤ C₁ * (C₂ * slowLog ((T - t)⁻¹) ^ θ) := mul_le_mul_of_nonneg_left hJ (by linarith)
      _ = (C₁ * C₂) * slowLog ((T - t)⁻¹) ^ θ := by ring
  have hAD_le : A ^ D ≤ (C₁ * C₂) ^ ((2 * D) / 5) * slowLog ((T - t)⁻¹) ^ ((1 : ℝ) / 5) := by
    have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hA52_le (by positivity : 0 ≤ (2 * D) / 5)
    have hlhs : (A ^ ((5 : ℝ) / 2)) ^ ((2 * D) / 5) = A ^ D := by
      rw [← Real.rpow_mul hA_pos.le]
      congr 1
      ring
    have hsl_pos : 0 < slowLog ((T - t)⁻¹) :=
      slowLog_pos (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))
    have hrhs : ((C₁ * C₂) * slowLog ((T - t)⁻¹) ^ θ) ^ ((2 * D) / 5) =
        (C₁ * C₂) ^ ((2 * D) / 5) * slowLog ((T - t)⁻¹) ^ ((1 : ℝ) / 5) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hsl_pos.le _),
        ← Real.rpow_mul hsl_pos.le]
      congr 2
      unfold θ
      field_simp [hD_pos.ne']
    rwa [hlhs, hrhs] at h_rpow
  calc
    slowLog (supNorm (u t))
        ≤ C_T * A ^ D := hlog_sup t ⟨ht.1, le_rfl⟩
    _ ≤ C_T * ((C₁ * C₂) ^ ((2 * D) / 5) * slowLog ((T - t)⁻¹) ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hAD_le (by linarith)
    _ = C₃ * slowLog ((T - t)⁻¹) ^ ((1 : ℝ) / 5) := by unfold C₃; ring

end RunningSupremumEstimates

section MildAndContinuation

/-! ### Concrete 3D heat and Oseen kernels, bounded mild solutions, and textbook inputs -/

/-- First spatial partial derivative `∂_k G_τ(z)` of the 3D heat kernel for `τ > 0`. -/
def heatDeriv1 (τ : ℝ) (z : Space) (k : Fin 3) : ℝ :=
  - (z k / (2 * τ)) * heatKernel τ z

/-- Second spatial partial derivative `∂_j ∂_k G_τ(z)` of the 3D heat kernel for `τ > 0`. -/
def heatDeriv2 (τ : ℝ) (z : Space) (j k : Fin 3) : ℝ :=
  (- (if j = k then (1 : ℝ) else 0) / (2 * τ) + (z j * z k) / (4 * τ ^ 2)) * heatKernel τ z

/-- Third spatial partial derivative `∂_i ∂_j ∂_k G_σ(z)` of the 3D heat kernel for `σ > 0`. -/
def heatDeriv3 (σ : ℝ) (z : Space) (i j k : Fin 3) : ℝ :=
  (((if j = k then z i else 0) + (if i = k then z j else 0) + (if i = j then z k else 0)) /
      (4 * σ ^ 2) -
    (z i * z j * z k) / (8 * σ ^ 3)) * heatKernel σ z

lemma inner_direction_self_or_zero (m k : Fin 3) :
    inner ℝ (direction m) (direction k) = if m = k then (1 : ℝ) else 0 := by
  fin_cases m <;> fin_cases k <;> simp [direction, PiLp.inner_apply]

lemma inner_direction_left (m : Fin 3) (z : Space) :
    inner ℝ (direction m) z = z m := by
  fin_cases m <;> simp [direction, PiLp.inner_apply]

lemma inner_direction_right (z : Space) (m : Fin 3) :
    inner ℝ z (direction m) = z m := by
  rw [real_inner_comm, inner_direction_left]

lemma hasFDerivAt_coord (m : Fin 3) (z : Space) :
    HasFDerivAt (fun y : Space => y m) (innerSL ℝ (direction m)) z := by
  have heq : (fun y : Space => y m) = (fun y : Space => innerSL ℝ (direction m) y) := by
    ext1 y
    simpa [innerSL_apply_apply] using (inner_direction_left m y).symm
  rw [heq]
  exact (innerSL ℝ (direction m)).hasFDerivAt

lemma hasFDerivAt_heatKernel {τ : ℝ} (hτ : 0 < τ) (z : Space) :
    HasFDerivAt (heatKernel τ) ((-(1 / (2 * τ)) * heatKernel τ z) • innerSL ℝ z) z := by
  have heq : heatKernel τ = fun y : Space =>
      (4 * Real.pi * τ) ^ (-(3 : ℝ) / 2) * Real.exp ((- (1 / (4 * τ))) * inner ℝ y y) := by
    ext1 y
    unfold heatKernel
    rw [real_inner_self_eq_norm_sq]
    ring_nf
  rw [heq]
  have hinner : HasFDerivAt (fun y : Space => inner ℝ y y) ((2 : ℝ) • innerSL ℝ z) z := by
    refine ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_fderiv ?_
    ext1 v
    simp [innerSL_apply_apply, real_inner_comm v z, two_mul]
  have hlin : HasFDerivAt (fun y : Space => (- (1 / (4 * τ))) * inner ℝ y y)
      ((-(1 / (2 * τ))) • innerSL ℝ z) z := by
    refine (hinner.const_mul (- (1 / (4 * τ)))).congr_fderiv ?_
    ext1 v
    simp
    field_simp [hτ.ne']
    ring
  have hexp := hlin.exp
  refine (hexp.const_mul ((4 * Real.pi * τ) ^ (-(3 : ℝ) / 2))).congr_fderiv ?_
  ext1 v
  simp
  ring

/-- Verification that `dx (heatKernel τ) k z = heatDeriv1 τ z k` for `τ > 0`. -/
lemma dx_heatKernel {τ : ℝ} (hτ : 0 < τ) (k : Fin 3) (z : Space) :
    dx (heatKernel τ) k z = heatDeriv1 τ z k := by
  unfold dx heatDeriv1
  rw [(hasFDerivAt_heatKernel hτ z).fderiv]
  simp [inner_direction_right]
  ring

/-- Verification that `dx (dx (heatKernel τ) k) j z = heatDeriv2 τ z j k` for `τ > 0`. -/
lemma dx2_heatKernel {τ : ℝ} (hτ : 0 < τ) (j k : Fin 3) (z : Space) :
    dx (dx (heatKernel τ) k) j z = heatDeriv2 τ z j k := by
  have hfn : dx (heatKernel τ) k = ((fun y : Space => - (1 / (2 * τ)) * y k) * heatKernel τ) := by
    ext1 y
    simp only [Pi.mul_apply]
    rw [dx_heatKernel hτ k y]
    unfold heatDeriv1
    ring
  rw [hfn]
  unfold dx heatDeriv2
  have h1 : HasFDerivAt (fun y : Space => - (1 / (2 * τ)) * y k)
      ((- (1 / (2 * τ))) • innerSL ℝ (direction k)) z :=
    (hasFDerivAt_coord k z).const_mul (- (1 / (2 * τ)))
  have hprod := h1.mul (hasFDerivAt_heatKernel hτ z)
  rw [hprod.fderiv]
  simp [inner_direction_self_or_zero k j, inner_direction_right]
  by_cases hjk : j = k
  · subst hjk; simp; field_simp [hτ.ne']; ring
  · have hkj : k ≠ j := Ne.symm hjk
    simp [hjk, hkj]; field_simp [hτ.ne']; ring

/-- Verification that `dx (dx (dx (heatKernel σ) k) j) i z = heatDeriv3 σ z i j k` for `σ > 0`. -/
lemma dx3_heatKernel {σ : ℝ} (hσ : 0 < σ) (i j k : Fin 3) (z : Space) :
    dx (dx (dx (heatKernel σ) k) j) i z = heatDeriv3 σ z i j k := by
  have hfn : dx (dx (heatKernel σ) k) j =
      ((fun y : Space => - (if j = k then (1 : ℝ) else 0) / (2 * σ) +
        (1 / (4 * σ ^ 2)) * (y j * y k)) * heatKernel σ) := by
    ext1 y
    simp only [Pi.mul_apply]
    rw [dx2_heatKernel hσ j k y]
    unfold heatDeriv2
    ring
  rw [hfn]
  unfold dx heatDeriv3
  have hmul_jk : HasFDerivAt (fun y : Space => y j * y k)
      (z j • innerSL ℝ (direction k) + z k • innerSL ℝ (direction j)) z := by
    change HasFDerivAt ((fun y : Space => y j) * (fun y : Space => y k)) _ z
    refine ((hasFDerivAt_coord j z).mul (hasFDerivAt_coord k z)).congr_fderiv ?_
    ext1 v
    simp [add_comm]
  have hpoly : HasFDerivAt
      (fun y : Space => - (if j = k then (1 : ℝ) else 0) / (2 * σ) + (1 / (4 * σ ^ 2)) * (y j * y k))
      ((1 / (4 * σ ^ 2)) • (z j • innerSL ℝ (direction k) + z k • innerSL ℝ (direction j))) z :=
    (hmul_jk.const_mul (1 / (4 * σ ^ 2))).const_add (- (if j = k then (1 : ℝ) else 0) / (2 * σ))
  have hprod := hpoly.mul (hasFDerivAt_heatKernel hσ z)
  rw [hprod.fderiv]
  simp [inner_direction_self_or_zero k i, inner_direction_self_or_zero j i, inner_direction_right]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> field_simp [hσ.ne'] <;> ring

/-- Integrability of `σ ↦ heatDeriv3 σ z i j k` on `(τ, ∞)` for every `τ > 0`
(justifying the improper heat-time integral in the Oseen kernel). -/
lemma integrableOn_heatDeriv3 {τ : ℝ} (hτ : 0 < τ) (z : Space) (i j k : Fin 3) :
    IntegrableOn (fun σ : ℝ => heatDeriv3 σ z i j k) (Ioi τ) volume := by
  let A₁ : ℝ := |(if j = k then z i else 0) + (if i = k then z j else 0) + (if i = j then z k else 0)|
  let A₂ : ℝ := |z i * z j * z k|
  let K : ℝ := ((4 * Real.pi) ^ (-(3 : ℝ) / 2)) * (A₁ / 4 + A₂ / (8 * τ))
  have hdom : IntegrableOn (fun σ : ℝ => K * σ ^ (-(7 : ℝ) / 2)) (Ioi τ) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(7 : ℝ) / 2 < -1) hτ).const_mul K
  have hcont : ContinuousOn (fun σ : ℝ => heatDeriv3 σ z i j k) (Ioi τ) := by
    intro σ hσ
    have hσ_pos : 0 < σ := hτ.trans hσ
    have h4piσ_pos : 0 < 4 * Real.pi * σ := by positivity
    unfold heatDeriv3 heatKernel
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul ?_ ?_
    · refine ContinuousAt.sub ?_ ?_
      · exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity)
      · exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3)) (by positivity)
    · refine ContinuousAt.mul ?_ ?_
      · exact ((continuousAt_const.mul continuousAt_id).rpow_const (Or.inl h4piσ_pos.ne'))
      · exact Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity))
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun σ hσ => ?_
  have hσ_pos : 0 < σ := hτ.trans hσ
  have hexp_le : Real.exp (- ‖z‖ ^ 2 / (4 * σ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hhk_nn : 0 ≤ heatKernel σ z := by
    unfold heatKernel
    positivity
  have hhk_le : heatKernel σ z ≤ (4 * Real.pi) ^ (-(3 : ℝ) / 2) * σ ^ (-(3 : ℝ) / 2) := by
    unfold heatKernel
    rw [show 4 * Real.pi * σ = (4 * Real.pi) * σ by ring,
      Real.mul_rpow (by positivity) hσ_pos.le]
    calc
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * σ ^ (-(3 : ℝ) / 2) * Real.exp (- ‖z‖ ^ 2 / (4 * σ))
          ≤ (4 * Real.pi) ^ (-(3 : ℝ) / 2) * σ ^ (-(3 : ℝ) / 2) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (4 * Real.pi) ^ (-(3 : ℝ) / 2) * σ ^ (-(3 : ℝ) / 2) := mul_one _
  have hpoly_le :
      |((if j = k then z i else 0) + (if i = k then z j else 0) + (if i = j then z k else 0)) /
          (4 * σ ^ 2) -
        (z i * z j * z k) / (8 * σ ^ 3)| ≤
        (A₁ / 4 + A₂ / (8 * τ)) * σ ^ (-(2 : ℝ)) := by
    have h1 : |((if j = k then z i else 0) + (if i = k then z j else 0) + (if i = j then z k else 0)) /
        (4 * σ ^ 2) - (z i * z j * z k) / (8 * σ ^ 3)| ≤
        A₁ / (4 * σ ^ 2) + A₂ / (8 * σ ^ 3) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < 4 * σ ^ 2),
        abs_of_pos (by positivity : 0 < 8 * σ ^ 3)]
    have h2 : A₂ / (8 * σ ^ 3) ≤ (A₂ / (8 * τ)) / (σ ^ 2) := by
      have hA₂_nn : 0 ≤ A₂ := abs_nonneg _
      have hστ : τ < σ := hσ
      have hmul : τ * σ ^ 2 ≤ σ * σ ^ 2 := mul_le_mul_of_nonneg_right hστ.le (sq_nonneg σ)
      have hden : 8 * τ * σ ^ 2 ≤ 8 * σ ^ 3 := by linarith
      rw [div_div]
      exact div_le_div_of_nonneg_left hA₂_nn (by positivity) hden
    have hpow2 : (σ ^ 2)⁻¹ = σ ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hσ_pos.le]
      norm_cast
    calc
      |((if j = k then z i else 0) + (if i = k then z j else 0) + (if i = j then z k else 0)) /
          (4 * σ ^ 2) - (z i * z j * z k) / (8 * σ ^ 3)|
          ≤ A₁ / (4 * σ ^ 2) + A₂ / (8 * σ ^ 3) := h1
      _ ≤ (A₁ / 4) / (σ ^ 2) + (A₂ / (8 * τ)) / (σ ^ 2) := by
            rw [show A₁ / (4 * σ ^ 2) = (A₁ / 4) / (σ ^ 2) by ring]
            linarith [h2]
      _ = (A₁ / 4 + A₂ / (8 * τ)) * (σ ^ 2)⁻¹ := by ring
      _ = (A₁ / 4 + A₂ / (8 * τ)) * σ ^ (-(2 : ℝ)) := by rw [hpow2]
  unfold heatDeriv3
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hhk_nn]
  calc
    |((if j = k then z i else 0) + (if i = k then z j else 0) + (if i = j then z k else 0)) /
        (4 * σ ^ 2) - (z i * z j * z k) / (8 * σ ^ 3)| * heatKernel σ z
        ≤ ((A₁ / 4 + A₂ / (8 * τ)) * σ ^ (-(2 : ℝ))) *
            ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * σ ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul hpoly_le hhk_le hhk_nn (by positivity)
    _ = K * (σ ^ (-(2 : ℝ)) * σ ^ (-(3 : ℝ) / 2)) := by unfold K; ring
    _ = K * σ ^ (-(7 : ℝ) / 2) := by
          rw [← Real.rpow_add hσ_pos]
          norm_num

/-- Integrability of `σ ↦ dx (dx (dx (heatKernel σ) k) j) i z` on `(τ, ∞)` for every `τ > 0`,
justifying the improper heat-time integral in the Oseen kernel directly in terms of `dx`. -/
lemma integrableOn_dx3_heatKernel {τ : ℝ} (hτ : 0 < τ) (z : Space) (i j k : Fin 3) :
    IntegrableOn (fun σ : ℝ => dx (dx (dx (heatKernel σ) k) j) i z) (Ioi τ) volume := by
  refine (integrableOn_heatDeriv3 hτ z i j k).congr_fun (fun σ hσ => ?_) measurableSet_Ioi
  exact (dx3_heatKernel (hτ.trans hσ) i j k z).symm

/-- Restriction of a `MildSolution` on `[t₀, t₂]` to any subinterval `[t₀, t₁]` with `t₀ < t₁ ≤ t₂`. -/
lemma MildSolution.restrict {w : Velocity} {u₀ : Space → Space} {t₀ t₁ t₂ : ℝ}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂) (hm : MildSolution w u₀ t₀ t₂) :
    MildSolution w u₀ t₀ t₁ where
  lt_time := ht₀₁
  init := hm.init
  continuous_on := hm.continuous_on.mono (prod_mono (Icc_subset_Icc_right ht₁₂) Subset.rfl)
  bounded := by
    rcases hm.bounded with ⟨B, hB⟩
    exact ⟨B, fun t ht x => hB t ⟨ht.1, ht.2.trans ht₁₂⟩ x⟩
  linear_integrable := fun t ht x => hm.linear_integrable t ⟨ht.1, ht.2.trans ht₁₂⟩ x
  spatial_integrable := fun t ht s hs x => hm.spatial_integrable t ⟨ht.1, ht.2.trans ht₁₂⟩ s hs x
  time_integrable := fun t ht x => hm.time_integrable t ⟨ht.1, ht.2.trans ht₁₂⟩ x
  duhamel := fun t ht x => hm.duhamel t ⟨ht.1, ht.2.trans ht₁₂⟩ x

/-- Leray's quantitative `L^∞` blowup rate lower bound `‖u(t₀)‖_∞ ≥ √c (T - t₀)^(-1/2)` prior to
breakdown, proved from bounded mild local well-posedness and classical bounded continuation. -/
lemma leray_supNorm_lower_bound
    (hMild : BoundedMildWellPosed) (hCont : BoundedClassicalContinuation) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (T : ℝ), 0 < T → ∀ (u : Velocity) (p : Pressure),
      ClassicalFlow u p (Ico 0 T) → breaksDown u p T →
      ∀ t₀ ∈ Ico 0 T, c₀ * ((T - t₀) ^ ((1 : ℝ) / 2))⁻¹ ≤ supNorm (u t₀) := by
  obtain ⟨c, hc_pos, hexist⟩ := hMild.existence
  refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc_pos, fun T hT u p hFlow hBreak t₀ ht₀ => ?_⟩
  have hbdd₀ : BddAbove (supNormSet (u t₀)) := hFlow.supNormSet_bddAbove ht₀
  have hsup_nn : 0 ≤ supNorm (u t₀) := supNorm_nonneg hbdd₀
  have hrem_pos : 0 < T - t₀ := sub_pos.mpr ht₀.2
  have hrpow_pos : 0 < (T - t₀) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hrem_pos _
  let L : ℝ := Real.sqrt c * ((T - t₀) ^ ((1 : ℝ) / 2))⁻¹
  have hL_pos : 0 < L := mul_pos (Real.sqrt_pos.mpr hc_pos) (inv_pos.mpr hrpow_pos)
  by_contra hlt
  push Not at hlt
  let M : ℝ := (supNorm (u t₀) + L) / 2
  have hM_pos : 0 < M := by unfold M; linarith
  have hsup_lt_M : supNorm (u t₀) < M := by unfold M; linarith
  have hM_lt_L : M < L := by unfold M; linarith
  have h_time_span : T < t₀ + c / M ^ 2 := by
    have hM2_lt : M ^ 2 < L ^ 2 := sq_lt_sq' (by linarith) hM_lt_L
    have hL2_eq : L ^ 2 = c / (T - t₀) := by
      unfold L
      rw [mul_pow, Real.sq_sqrt hc_pos.le, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hrem_pos.le]
      norm_num
      ring
    rw [hL2_eq] at hM2_lt
    have h1 : M ^ 2 * (T - t₀) < c := (lt_div_iff₀ hrem_pos).mp hM2_lt
    have h2 : T - t₀ < c / M ^ 2 :=
      (lt_div_iff₀ (sq_pos_of_pos hM_pos)).mpr (by linarith [h1])
    linarith
  have hu₀_smooth : ContDiff ℝ ∞ (u t₀) := hFlow.contDiff_slice_Ico ht₀
  have hu₀_div : ∀ x : Space, divV (u t₀) x = 0 := fun x => hFlow.solenoidal t₀ ht₀ x (mem_univ x)
  have hu₀_le : ∀ x : Space, ‖u t₀ x‖ ≤ M := fun x =>
    (norm_le_supNorm hbdd₀ x).trans hsup_lt_M.le
  obtain ⟨w, hw_mild, hw_bound⟩ := hexist t₀ M hM_pos (u t₀) hu₀_smooth hu₀_div hu₀_le
  obtain ⟨B_early, _, hBearly_nn, _, hbounds_early⟩ := hFlow.uniform_bounds_on_Icc ht₀.1 ht₀.2
  have hunif : ∀ s ∈ Ico 0 T, ∀ x : Space, ‖u s x‖ ≤ max B_early (2 * M) := by
    intro s hs x
    by_cases hscase : s ≤ t₀
    · exact ((hbounds_early s ⟨hs.1, hscase⟩).1 x).trans (le_max_left _ _)
    · push Not at hscase
      have hFlow_sub : ClassicalFlow u p (Icc t₀ s) :=
        hFlow.restrict_Icc ht₀.1 hscase hs.2
      have hu_mild : MildSolution u (u t₀) t₀ s :=
        hMild.of_classicalFlow u p t₀ s hscase hFlow_sub
      have hw_sub : MildSolution w (u t₀) t₀ s :=
        hw_mild.restrict hscase (hs.2.le.trans h_time_span.le)
      have heq : u s x = w s x :=
        hMild.unique u w (u t₀) t₀ s hu_mild hw_sub s ⟨hscase.le, le_rfl⟩ x
      rw [heq]
      exact (hw_bound s ⟨hscase.le, hs.2.le.trans h_time_span.le⟩ x).trans (le_max_right _ _)
  exact hCont T hT u p hFlow ⟨max B_early (2 * M), hunif⟩ hBreak

end MildAndContinuation

section MainCorollary

/-- Final double-logarithmic exponent comparison as `t ↑ T`:
`slowLog (c₀ * (T - t)^(-1/2))` exceeds `C₃ * slowLog((T - t)⁻¹)^(1/5)` at late times `t ∈ [T/2, T)`. -/
lemma slowLog_exponent_contradiction
    {T c₀ C₃ : ℝ} (hT : 0 < T) (hc₀ : 0 < c₀) (hC₃ : 1 < C₃) {u : Velocity}
    (hupper : ∀ t ∈ Ico (T / 2) T,
      slowLog (supNorm (u t)) ≤ C₃ * slowLog ((T - t)⁻¹) ^ ((1 : ℝ) / 5))
    (hlower : ∀ t ∈ Ico 0 T, c₀ * ((T - t) ^ ((1 : ℝ) / 2))⁻¹ ≤ supNorm (u t)) :
    False := by
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  let Z₀ : ℝ := C₃ + Real.log 8 + 2
  have hZ₀_gt : 3 < Z₀ := by unfold Z₀; linarith
  let R : ℝ := max (max (c₀⁻¹ ^ (4 : ℕ)) (Real.exp (8 * Real.exp 1)))
    (max (4 / T) (Real.exp (Real.exp (Z₀ ^ (5 : ℕ)))))
  have hR_ge_exp8e : Real.exp (8 * Real.exp 1) ≤ R :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hR_ge_c : c₀⁻¹ ^ (4 : ℕ) ≤ R :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_4T : 4 / T ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hR_ge_Z : Real.exp (Real.exp (Z₀ ^ (5 : ℕ))) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h_e_ge_2 : (2 : ℝ) ≤ Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have hR_gt_2 : 2 < R := by
    have h1 : (2 : ℝ) < Real.exp (8 * Real.exp 1) := by
      have : Real.exp 1 < Real.exp (8 * Real.exp 1) :=
        Real.exp_lt_exp.mpr (by linarith [Real.exp_pos 1])
      linarith
    exact h1.trans_le hR_ge_exp8e
  have hR_pos : 0 < R := by linarith
  let t : ℝ := T - R⁻¹
  have hRinv_le : R⁻¹ ≤ T / 4 := by
    have h4T_pos : 0 < 4 / T := by positivity
    have h1 : R⁻¹ ≤ (4 / T)⁻¹ := inv_anti₀ h4T_pos hR_ge_4T
    simpa [inv_div] using h1
  have ht_Ico_half : t ∈ Ico (T / 2) T := by
    refine ⟨by unfold t; linarith, ?_⟩
    unfold t
    linarith [inv_pos.mpr hR_pos]
  have ht_Ico : t ∈ Ico 0 T := ⟨by linarith [ht_Ico_half.1], ht_Ico_half.2⟩
  have hTt : T - t = R⁻¹ := by unfold t; ring
  have hTt_inv : (T - t)⁻¹ = R := by rw [hTt, inv_inv]
  have hTt_rpow_inv : ((T - t) ^ ((1 : ℝ) / 2))⁻¹ = R ^ ((1 : ℝ) / 2) := by
    rw [hTt, Real.inv_rpow hR_pos.le, inv_inv]
  have h_up : slowLog (supNorm (u t)) ≤ C₃ * slowLog R ^ ((1 : ℝ) / 5) := by
    have h := hupper t ht_Ico_half
    rwa [hTt_inv] at h
  have h_lo_sup : c₀ * R ^ ((1 : ℝ) / 2) ≤ supNorm (u t) := by
    have h := hlower t ht_Ico
    rwa [hTt_rpow_inv] at h
  have h_slow_chain : slowLog (c₀ * R ^ ((1 : ℝ) / 2)) ≤ C₃ * slowLog R ^ ((1 : ℝ) / 5) :=
    (slowLog_mono (by positivity) h_lo_sup).trans h_up
  -- Step 1: prove `slowLog R - log 8 ≤ slowLog (c₀ * R^(1/2))`
  have hR14_le : R ^ ((1 : ℝ) / 4) ≤ c₀ * R ^ ((1 : ℝ) / 2) := by
    have hc_inv_le : c₀⁻¹ ≤ R ^ ((1 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hR_ge_c (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 4)
      have h2 : (c₀⁻¹ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = c₀⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hc₀.le)]
        norm_num
      rwa [h2] at h1
    have hmul : 1 ≤ c₀ * R ^ ((1 : ℝ) / 4) := by
      calc
        (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀.ne').symm
        _ ≤ c₀ * R ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hc_inv_le hc₀.le
    calc
      R ^ ((1 : ℝ) / 4) = 1 * R ^ ((1 : ℝ) / 4) := (one_mul _).symm
      _ ≤ (c₀ * R ^ ((1 : ℝ) / 4)) * R ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hR_pos.le _)
      _ = c₀ * (R ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 4)) := by ring
      _ = c₀ * R ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hR_pos]
            norm_num
  have h_log_lower : (1 / 4 : ℝ) * Real.log R ≤
      Real.log (Real.exp (Real.exp 1) + c₀ * R ^ ((1 : ℝ) / 2)) := by
    have h1 : R ^ ((1 : ℝ) / 4) ≤ Real.exp (Real.exp 1) + c₀ * R ^ ((1 : ℝ) / 2) := by
      linarith [Real.exp_pos (Real.exp 1), hR14_le]
    calc
      (1 / 4 : ℝ) * Real.log R
          = Real.log (R ^ ((1 : ℝ) / 4)) := (Real.log_rpow hR_pos _).symm
      _ ≤ Real.log (Real.exp (Real.exp 1) + c₀ * R ^ ((1 : ℝ) / 2)) :=
            Real.log_le_log (Real.rpow_pos_of_pos hR_pos _) h1
  have h_log_upper : Real.log (Real.exp (Real.exp 1) + R) ≤ 2 * Real.log R := by
    have h_ee_le_R : Real.exp (Real.exp 1) ≤ R :=
      (Real.exp_le_exp.mpr (by linarith [Real.exp_pos 1])).trans hR_ge_exp8e
    have h1 : Real.exp (Real.exp 1) + R ≤ R ^ (2 : ℕ) := by
      nlinarith [h_ee_le_R, hR_gt_2]
    calc
      Real.log (Real.exp (Real.exp 1) + R)
          ≤ Real.log (R ^ (2 : ℕ)) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have h_slow_diff : slowLog R - Real.log 8 ≤ slowLog (c₀ * R ^ ((1 : ℝ) / 2)) := by
    have h_in_pos : 0 < Real.log (Real.exp (Real.exp 1) + R) :=
      Real.log_pos (by linarith [Real.exp_pos (Real.exp 1), hR_gt_2])
    have h_eight : (1 / 8 : ℝ) * Real.log (Real.exp (Real.exp 1) + R) ≤
        Real.log (Real.exp (Real.exp 1) + c₀ * R ^ ((1 : ℝ) / 2)) := by
      linarith [h_log_lower, h_log_upper]
    unfold slowLog
    calc
      Real.log (Real.log (Real.exp (Real.exp 1) + R)) - Real.log 8
          = Real.log ((1 / 8 : ℝ) * Real.log (Real.exp (Real.exp 1) + R)) := by
            rw [show (1 / 8 : ℝ) * Real.log (Real.exp (Real.exp 1) + R) =
              Real.log (Real.exp (Real.exp 1) + R) / 8 by ring,
              Real.log_div h_in_pos.ne' (by norm_num)]
      _ ≤ Real.log (Real.log (Real.exp (Real.exp 1) + c₀ * R ^ ((1 : ℝ) / 2))) :=
            Real.log_le_log (by positivity) h_eight
  -- Step 2: prove `C₃ * slowLog R ^ (1/5) < slowLog R - log 8`
  let Y : ℝ := slowLog R
  let Z : ℝ := Y ^ ((1 : ℝ) / 5)
  have hY_ge_Z0 : Z₀ ^ (5 : ℕ) ≤ Y := by
    unfold Y slowLog
    have h1 : Real.exp (Real.exp (Z₀ ^ (5 : ℕ))) ≤ Real.exp (Real.exp 1) + R := by
      linarith [Real.exp_pos (Real.exp 1), hR_ge_Z]
    have h2 : Real.exp (Z₀ ^ (5 : ℕ)) ≤ Real.log (Real.exp (Real.exp 1) + R) := by
      rw [← Real.log_exp (Real.exp (Z₀ ^ (5 : ℕ)))]
      exact Real.log_le_log (Real.exp_pos _) h1
    rw [← Real.log_exp (Z₀ ^ (5 : ℕ))]
    exact Real.log_le_log (Real.exp_pos _) h2
  have hZ_ge : Z₀ ≤ Z := by
    have h1 := Real.rpow_le_rpow (by positivity) hY_ge_Z0 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 5)
    have h2 : (Z₀ ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = Z₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h2] at h1
  have hY_pos : 0 < Y := slowLog_pos hR_pos.le
  have hY_eq_Z5 : Y = Z ^ (5 : ℕ) := by
    unfold Z
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]
    norm_num
  have h_poly : C₃ * Z + Real.log 8 < Z ^ (5 : ℕ) := by
    have hZ_gt_3 : 3 < Z := hZ₀_gt.trans_le hZ_ge
    have hZ2 : 9 ≤ Z ^ (2 : ℕ) := by nlinarith
    have hZ3 : 27 ≤ Z ^ (3 : ℕ) := by nlinarith
    have hZ4 : Z₀ ≤ Z ^ (4 : ℕ) := by
      have : 27 * Z ≤ Z ^ (4 : ℕ) := by
        calc
          27 * Z ≤ Z ^ (3 : ℕ) * Z := mul_le_mul_of_nonneg_right hZ3 (by linarith)
          _ = Z ^ (4 : ℕ) := by ring
      linarith
    have hmulZ : Z₀ * Z ≤ Z ^ (5 : ℕ) := by
      calc
        Z₀ * Z ≤ Z ^ (4 : ℕ) * Z := mul_le_mul_of_nonneg_right hZ4 (by linarith)
        _ = Z ^ (5 : ℕ) := by ring
    unfold Z₀ at hmulZ
    nlinarith [hlog8_pos, hC₃, hZ_gt_3, hmulZ]
  have h_strict : C₃ * slowLog R ^ ((1 : ℝ) / 5) < slowLog R - Real.log 8 := by
    change C₃ * Z < Y - Real.log 8
    rw [hY_eq_Z5]
    linarith [h_poly]
  linarith [h_slow_diff, h_slow_chain, h_strict]

/-- **Corollary 5.2** (`GlobalBound → GlobalOrlicz`):
Assuming standard quantitative bounded mild well-posedness on `[t₀, t₀ + c / M²]` and bounded
continuation of classical finite-energy solutions, the double-exponential critical estimate
`GlobalBound` implies the double-logarithmic Orlicz blowup criterion `GlobalOrlicz`. -/
theorem globalOrlicz_of_globalBound
    (hMild : BoundedMildWellPosed)
    (hCont : BoundedClassicalContinuation)
    (hGB : GlobalBound) :
    GlobalOrlicz := by
  obtain ⟨C₀, hC₀_pos, hGB₀⟩ := hGB 0
  obtain ⟨c₀, hc₀_pos, hLeray⟩ := leray_supNorm_lower_bound hMild hCont
  let D : ℝ := max C₀ 1
  have hD_pos : 0 < D := lt_max_of_lt_left hC₀_pos
  let θ : ℝ := 1 / (2 * D)
  have hθ_pos : 0 < θ := by positivity
  refine ⟨θ, θ, hθ_pos, hθ_pos, fun T hT u p hFlow hBreak => ?_⟩
  by_contra hno
  obtain ⟨C₃, hC₃_gt, hupper⟩ :=
    slowLog_supNorm_le_one_fifth hC₀_pos hGB₀ hT hFlow hno
  have hlower : ∀ t ∈ Ico 0 T, c₀ * ((T - t) ^ ((1 : ℝ) / 2))⁻¹ ≤ supNorm (u t) :=
    hLeray T hT u p hFlow hBreak
  exact slowLog_exponent_contradiction hT hc₀_pos hC₃_gt hupper hlower

end MainCorollary

end CriticalFlow
