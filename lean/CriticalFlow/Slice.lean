-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Persistence

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! ## Section 3: Spatial `L³` integrability of `ClassicalFlow` slices via `H³ ↪ L^∞` -/

/-- For a `ClassicalFlow` on `I`, each time slice `u t` (`t ∈ I`) is spatially continuous. -/
lemma ClassicalFlow.continuous_slice {u : Velocity} {pressure : Pressure} {I : Set ℝ}
    (hflow : ClassicalFlow u pressure I) {t : ℝ} (ht : t ∈ I) :
    Continuous (u t) := by
  have hcont : ContinuousOn (Function.uncurry u) (I ×ˢ univ) :=
    hflow.velocity.continuousOn
  exact hcont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, trivial⟩)

/-- For a `ClassicalFlow` on `I`, each time slice `u t` (`t ∈ I`) is spatially `C^∞`. -/
lemma ClassicalFlow.contDiff_slice {u : Velocity} {pressure : Pressure} {I : Set ℝ}
    (hflow : ClassicalFlow u pressure I) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ ∞ (u t) := by
  have hslice : ContDiffOn ℝ ∞ (u t) univ :=
    hflow.velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht, trivial⟩)
  exact contDiffOn_univ.mp hslice

/-- On any `UniqueDiffOn` time interval `I`, the `j`-th spatial derivative of `u t` (`t ∈ I`) is
bounded in norm by the `j`-th spacetime `iteratedFDerivWithin` on `I ×ˢ univ`. -/
lemma ClassicalFlow.norm_iteratedFDeriv_slice_le {u : Velocity} {pressure : Pressure} {I : Set ℝ}
    (hflow : ClassicalFlow u pressure I) (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I)
    (j : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ j (u t) x‖ ≤
      ‖iteratedFDerivWithin ℝ j (Function.uncurry u) (I ×ˢ univ) (t, x)‖ := by
  have hs : UniqueDiffOn ℝ (I ×ˢ (univ : Set Space)) := hI.prod uniqueDiffOn_univ
  let L : Space →L[ℝ] ℝ × Space := ContinuousLinearMap.inr ℝ ℝ Space
  let g : Space →ᴬ[ℝ] ℝ × Space :=
    ContinuousAffineMap.const (R := ℝ) (P := Space) (t, (0 : Space)) + L.toContinuousAffineMap
  have hg_apply : ∀ y : Space, g y = (t, y) := by
    intro y
    change (t, (0 : Space)) + ((0 : ℝ), y) = (t, y)
    ext <;> simp
  have hg_comp : Function.uncurry u ∘ g = u t := by
    ext y
    simp [hg_apply]
  have hg_pre : g ⁻¹' (I ×ˢ (univ : Set Space)) = univ := by
    ext y
    simp [hg_apply, ht]
  have hg_lin : g.contLinear = L := by
    ext y <;> simp [g, L]
  have hj_le : ((j : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞) := by simp
  have hft :=
    (((hflow.velocity.of_le hj_le).ftaylorSeriesWithin hs).comp_continuousAffineMap
      g).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl
      (by rw [hg_pre]; exact uniqueDiffOn_univ)
      (by rw [hg_pre]; exact mem_univ x)
  rw [hg_comp, hg_pre, iteratedFDerivWithin_univ, hg_apply, hg_lin] at hft
  rw [← hft]
  have hL_le : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound L zero_le_one (fun v => by simp [L, Prod.norm_def])
  calc
    ‖(iteratedFDerivWithin ℝ j (Function.uncurry u) (I ×ˢ univ) (t, x)).compContinuousLinearMap
        (fun _ => L)‖
      ≤ ‖iteratedFDerivWithin ℝ j (Function.uncurry u) (I ×ˢ univ) (t, x)‖ * ∏ _ : Fin j, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDerivWithin ℝ j (Function.uncurry u) (I ×ˢ univ) (t, x)‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Finset.prod_const, Finset.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hL_le
    _ = ‖iteratedFDerivWithin ℝ j (Function.uncurry u) (I ×ˢ univ) (t, x)‖ := mul_one _

/-- For a `ClassicalFlow` on `Ico 0 T`, every spatial `iteratedFDeriv` of `u t` (`t ∈ Ico 0 T`) is
square-integrable on `Space`. -/
lemma ClassicalFlow.integrable_norm_iteratedFDeriv_sq
    {u : Velocity} {pressure : Pressure} {T : ℝ}
    (hflow : ClassicalFlow u pressure (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) (j : ℕ) :
    Integrable (fun x => ‖iteratedFDeriv ℝ j (u t) x‖ ^ 2) volume := by
  obtain ⟨B, hB⟩ :=
    hflow.u_energy {t} isCompact_singleton (singleton_subset_iff.mpr ht) j
  have hBt := hB t (mem_singleton t)
  have hsmooth : ContDiff ℝ ∞ (u t) := hflow.contDiff_slice ht
  have haesm : AEStronglyMeasurable (iteratedFDeriv ℝ j (u t)) volume :=
    (hsmooth.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  have hmono : eLpNorm (iteratedFDeriv ℝ j (u t)) 2 volume ≤ B :=
    (eLpNorm_mono haesm (hflow.norm_iteratedFDeriv_slice_le (uniqueDiffOn_Ico 0 T) ht j)).trans hBt
  have hmem : MemLp (iteratedFDeriv ℝ j (u t)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hmono.trans_lt ENNReal.coe_lt_top)
  exact hmem.integrable_norm_pow (by norm_num)

/-- One-dimensional Fundamental Theorem of Calculus stepping inequality along basis vector
`direction i`: bounds `‖D^j f(z)‖` by the unit-segment average of `‖D^j f‖ + ‖D^{j+1} f‖`. -/
lemma norm_iteratedFDeriv_le_add_setIntegral {f : Space → Space}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) (i : Fin 3) (z : Space) :
    ‖iteratedFDeriv ℝ j f z‖ ≤
      (∫ s in Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j f (z + s • direction i)‖) +
      (∫ s in Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (j + 1) f (z + s • direction i)‖) := by
  let F : Space → (Space [×j]→L[ℝ] Space) := iteratedFDeriv ℝ j f
  have hF_smooth : ContDiff ℝ ∞ F := hf.iteratedFDeriv_right (m := ∞) (i := j) (by simp)
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable (by simp)
  have hF_cont : Continuous F := hF_smooth.continuous
  have hF1_cont : Continuous (iteratedFDeriv ℝ (j + 1) f) :=
    hf.continuous_iteratedFDeriv (by simp)
  let γ : ℝ → Space := fun τ => z + τ • direction i
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (direction i) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => τ • direction i) ((1 : ℝ) • direction i) τ :=
      (hasDerivAt_id τ).smul_const (direction i)
    rw [one_smul] at h1
    exact h1.const_add z
  let φ : ℝ → (Space [×j]→L[ℝ] Space) := F ∘ γ
  let φ' : ℝ → (Space [×j]→L[ℝ] Space) := fun τ => fderiv ℝ F (γ τ) (direction i)
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ :=
    fun τ => (hF_diff (γ τ)).hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ)
  have hφ'_cont : Continuous φ' := by
    have hfderiv_cont : Continuous (fderiv ℝ F) :=
      (hF_smooth.fderiv_right (m := ∞) (by simp)).continuous
    exact (ContinuousLinearMap.apply ℝ (Space [×j]→L[ℝ] Space) (direction i)).continuous.comp
      (hfderiv_cont.comp hγ_cont)
  have hdir_norm : ‖direction i‖ = 1 := by simp [direction]
  have hφ'_norm : ∀ τ : ℝ, ‖φ' τ‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f (γ τ)‖ := by
    intro τ
    calc
      ‖φ' τ‖ ≤ ‖fderiv ℝ F (γ τ)‖ * ‖direction i‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ F (γ τ)‖ := by rw [hdir_norm, mul_one]
      _ = ‖iteratedFDeriv ℝ (j + 1) f (γ τ)‖ := norm_fderiv_iteratedFDeriv
  have hint_φ'_Icc : IntegrableOn (fun τ => ‖φ' τ‖) (Icc (0 : ℝ) 1) volume :=
    hφ'_cont.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hint_F_Icc : IntegrableOn (fun s => ‖F (γ s)‖) (Icc (0 : ℝ) 1) volume :=
    (hF_cont.comp hγ_cont).norm.continuousOn.integrableOn_compact isCompact_Icc
  have hint_F1_Icc :
      IntegrableOn (fun τ => ‖iteratedFDeriv ℝ (j + 1) f (γ τ)‖) (Icc (0 : ℝ) 1) volume :=
    (hF1_cont.comp hγ_cont).norm.continuousOn.integrableOn_compact isCompact_Icc
  let C₁ : ℝ := ∫ τ in Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (j + 1) f (γ τ)‖
  have hpoint : ∀ s ∈ Icc (0 : ℝ) 1, ‖F z‖ ≤ ‖F (γ s)‖ + C₁ := by
    intro s hs
    have hftc : ∫ τ in (0 : ℝ)..s, φ' τ = φ s - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ => hφ_deriv τ) (hφ'_cont.intervalIntegrable 0 s)
    have hφ0 : φ 0 = F z := by simp [φ, γ]
    have hsub : F z = φ s - ∫ τ in (0 : ℝ)..s, φ' τ := by
      rw [hftc, hφ0]
      abel
    have hnorm_sub : ‖F z‖ ≤ ‖φ s‖ + ‖∫ τ in (0 : ℝ)..s, φ' τ‖ := by
      rw [hsub]
      exact norm_sub_le _ _
    have hint_le : ‖∫ τ in (0 : ℝ)..s, φ' τ‖ ≤ C₁ := by
      rw [intervalIntegral.integral_of_le hs.1]
      have hsub_set : Ioc (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
      calc
        ‖∫ τ in Ioc (0 : ℝ) s, φ' τ‖
          ≤ ∫ τ in Ioc (0 : ℝ) s, ‖φ' τ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ τ in Icc (0 : ℝ) 1, ‖φ' τ‖ :=
            setIntegral_mono_set hint_φ'_Icc (ae_of_all _ fun _ => norm_nonneg _)
              (ae_of_all _ hsub_set)
        _ ≤ C₁ := setIntegral_mono hint_φ'_Icc hint_F1_Icc hφ'_norm
    simp only [φ, Function.comp_apply] at hnorm_sub
    linarith
  have hvol1 : volume.real (Icc (0 : ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc]
  have hint_constL : IntegrableOn (fun _ : ℝ => ‖F z‖) (Icc (0 : ℝ) 1) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have hint_constR : IntegrableOn (fun _ : ℝ => C₁) (Icc (0 : ℝ) 1) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  calc
    ‖F z‖ = volume.real (Icc (0 : ℝ) 1) * ‖F z‖ := by rw [hvol1, one_mul]
    _ = ∫ _s in Icc (0 : ℝ) 1, ‖F z‖ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ s in Icc (0 : ℝ) 1, (‖F (γ s)‖ + C₁) :=
        setIntegral_mono_on hint_constL (hint_F_Icc.add hint_constR) measurableSet_Icc hpoint
    _ = (∫ s in Icc (0 : ℝ) 1, ‖F (γ s)‖) + ∫ _s in Icc (0 : ℝ) 1, C₁ :=
        integral_add hint_F_Icc hint_constR
    _ = (∫ s in Icc (0 : ℝ) 1, ‖F (γ s)‖) + C₁ := by
        rw [setIntegral_const, smul_eq_mul, hvol1, one_mul]

/-- Measure-preserving coordinate equivalence `(t₀, (t₁, t₂)) ↦ x + t₀ e₀ + t₁ e₁ + t₂ e₂`
from `ℝ × (ℝ × ℝ)` onto `Space`. -/
def coordEquiv (x : Space) : (ℝ × (ℝ × ℝ)) ≃ᵐ Space :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).trans
        (Homeomorph.toMeasurableEquiv (Homeomorph.addLeft x))))

lemma measurePreserving_coordEquiv (x : Space) :
    MeasurePreserving (coordEquiv x) volume volume := by
  unfold coordEquiv
  refine (((MeasurePreserving.id volume).prod
    (measurePreserving_finTwoArrow volume).symm).trans ?_)
  refine ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans ?_
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm).trans
    (measurePreserving_add_left volume x)

lemma coordEquiv_apply (x : Space) (p : ℝ × (ℝ × ℝ)) :
    coordEquiv x p =
      x + p.1 • direction 0 + p.2.1 • direction 1 + p.2.2 • direction 2 := by
  ext i
  fin_cases i
  · change x.ofLp 0 + p.1 = _
    simp [direction]
  · change x.ofLp 1 + p.2.1 = _
    simp [direction]
  · change x.ofLp 2 + p.2.2 = _
    simp [direction]

/-- Iterated unit-cube average of a continuous square-integrable function on `Space` is bounded
uniformly in `x` by `(1 / 2) * ∫ g^2 + 1 / 2`. -/
lemma triple_setIntegral_le_half_add_integral_sq {g : Space → ℝ}
    (hg_cont : Continuous g) (hg_int : Integrable (fun z => g z ^ 2) volume) (x : Space) :
    (∫ t₀ in Icc (0 : ℝ) 1, ∫ t₁ in Icc (0 : ℝ) 1, ∫ t₂ in Icc (0 : ℝ) 1,
      g (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)) ≤
      (1 / 2 : ℝ) * (∫ z : Space, g z ^ 2) + 1 / 2 := by
  let I1 : Set ℝ := Icc 0 1
  let Q2 : Set (ℝ × ℝ) := I1 ×ˢ I1
  let Q3 : Set (ℝ × (ℝ × ℝ)) := I1 ×ˢ Q2
  let G : ℝ × (ℝ × ℝ) → ℝ := g ∘ coordEquiv x
  have hG_eq : ∀ p : ℝ × (ℝ × ℝ),
      G p = g (x + p.1 • direction 0 + p.2.1 • direction 1 + p.2.2 • direction 2) := by
    intro p
    simp [G, coordEquiv_apply]
  have hG_cont : Continuous G := by
    rw [funext hG_eq]
    fun_prop
  have hQ2_compact : IsCompact Q2 := isCompact_Icc.prod isCompact_Icc
  have hQ3_compact : IsCompact Q3 := isCompact_Icc.prod hQ2_compact
  have hint_G_Q3 : IntegrableOn G Q3 volume :=
    hG_cont.continuousOn.integrableOn_compact hQ3_compact
  have hint_G2_Q3 : IntegrableOn (fun p => (G p) ^ 2) Q3 volume :=
    (hG_cont.pow 2).continuousOn.integrableOn_compact hQ3_compact
  have hfubini :
      (∫ t₀ in I1, ∫ t₁ in I1, ∫ t₂ in I1,
        g (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)) = ∫ p in Q3, G p := by
    have h1 : ∫ p in Q3, G p = ∫ t₀ in I1, ∫ q in Q2, G (t₀, q) := by
      dsimp [Q3]
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod G (by rwa [← Measure.volume_eq_prod])
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Icc (fun t₀ _ => ?_)
    have hGt₀_cont : Continuous (fun q : ℝ × ℝ => G (t₀, q)) :=
      hG_cont.comp (continuous_const.prodMk continuous_id)
    have hint_t₀ : IntegrableOn (fun q : ℝ × ℝ => G (t₀, q)) Q2 volume :=
      hGt₀_cont.continuousOn.integrableOn_compact hQ2_compact
    have h2 : ∫ q in Q2, G (t₀, q) = ∫ t₁ in I1, ∫ t₂ in I1, G (t₀, (t₁, t₂)) := by
      dsimp [Q2]
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod (fun q : ℝ × ℝ => G (t₀, q)) (by rwa [← Measure.volume_eq_prod])
    rw [h2]
    simp_rw [hG_eq]
  rw [hfubini]
  have hQ3_fin : volume Q3 < ⊤ := hQ3_compact.measure_lt_top
  have hQ3_vol : volume.real Q3 = 1 := by
    dsimp only [Q3, Q2, I1, Measure.real]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc]
    norm_num
  have hint_const : IntegrableOn (fun _ : ℝ × (ℝ × ℝ) => (1 / 2 : ℝ)) Q3 volume :=
    integrableOn_const hQ3_fin.ne
  have hQ3_quad :
      ∫ p in Q3, G p ≤ (1 / 2 : ℝ) * (∫ p in Q3, (G p) ^ 2) + 1 / 2 := by
    calc
      ∫ p in Q3, G p
        ≤ ∫ p in Q3, ((1 / 2 : ℝ) * (G p) ^ 2 + 1 / 2) := by
          refine setIntegral_mono hint_G_Q3 ((hint_G2_Q3.const_mul _).add hint_const) (fun p => ?_)
          nlinarith [sq_nonneg (G p - 1)]
      _ = (∫ p in Q3, (1 / 2 : ℝ) * (G p) ^ 2) + ∫ _p in Q3, (1 / 2 : ℝ) :=
          integral_add (hint_G2_Q3.const_mul _) hint_const
      _ = (1 / 2 : ℝ) * (∫ p in Q3, (G p) ^ 2) + 1 / 2 := by
          rw [integral_const_mul, setIntegral_const, smul_eq_mul, hQ3_vol, one_mul]
  have hmp := measurePreserving_coordEquiv x
  have hG2_int : Integrable (fun p => (G p) ^ 2) volume :=
    (hmp.integrable_comp_emb (coordEquiv x).measurableEmbedding).mpr hg_int
  have hQ3_le_univ : ∫ p in Q3, (G p) ^ 2 ≤ ∫ z : Space, g z ^ 2 := by
    calc
      ∫ p in Q3, (G p) ^ 2
        ≤ ∫ p : ℝ × (ℝ × ℝ), (G p) ^ 2 :=
          setIntegral_le_integral hG2_int (ae_of_all _ fun p => sq_nonneg (G p))
      _ = ∫ z : Space, g z ^ 2 := hmp.integral_comp' (fun z => g z ^ 2)
  linarith

/-- Universal Sobolev-type `L³` integrability for smooth finite-energy fields on `ℝ³`:
if `f : Space → Space` is `C^∞` and its derivatives of order `j ≤ 3` are in `L²(Space)`, then `f`
is uniformly bounded and `‖f ·‖³` is integrable on `Space`. -/
theorem integrable_cube_of_contDiff_l2_derivs {f : Space → Space}
    (hf : ContDiff ℝ ∞ f)
    (hL2 : ∀ j ≤ 3, Integrable (fun x => ‖iteratedFDeriv ℝ j f x‖ ^ 2) volume) :
    Integrable (fun x => ‖f x‖ ^ 3) volume := by
  let I1 : Set ℝ := Icc 0 1
  let nF : ℕ → Space → ℝ := fun j z => ‖iteratedFDeriv ℝ j f z‖
  have hnF_cont : ∀ j : ℕ, Continuous (nF j) :=
    fun j => (hf.continuous_iteratedFDeriv (by simp)).norm
  have hnF_nonneg : ∀ (j : ℕ) (z : Space), 0 ≤ nF j z :=
    fun _ _ => norm_nonneg _
  let avg1 : Fin 3 → (Space → ℝ) → Space → ℝ :=
    fun i g z => ∫ s in I1, g (z + s • direction i)
  let avg2 : (Space → ℝ) → Space → ℝ :=
    fun g z => ∫ t₁ in I1, ∫ t₂ in I1, g (z + t₁ • direction 1 + t₂ • direction 2)
  let avg3 : (Space → ℝ) → Space → ℝ :=
    fun g x => ∫ t₀ in I1, ∫ t₁ in I1, ∫ t₂ in I1,
      g (x + t₀ • direction 0 + t₁ • direction 1 + t₂ • direction 2)
  have hint1 : ∀ (j : ℕ) (i : Fin 3) (z : Space),
      IntegrableOn (fun s => nF j (z + s • direction i)) I1 volume := by
    intro j i z
    have hcont : Continuous (fun s : ℝ => nF j (z + s • direction i)) :=
      (hnF_cont j).comp (continuous_const.add (continuous_id.smul continuous_const))
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hint_avg1_2 : ∀ (j : ℕ) (z : Space),
      IntegrableOn (fun t₁ => avg1 2 (nF j) (z + t₁ • direction 1)) I1 volume := by
    intro j z
    let H : ℝ × ℝ → ℝ := fun p => nF j (z + p.1 • direction 1 + p.2 • direction 2)
    have hH_cont : Continuous H := by dsimp [H]; fun_prop
    have hH_int : Integrable H ((volume.restrict I1).prod (volume.restrict I1)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hH_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hleft := hH_int.integral_norm_prod_left
    have h_eq : (fun t₁ : ℝ => ∫ t₂ : ℝ, ‖H (t₁, t₂)‖ ∂(volume.restrict I1)) =
        (fun t₁ : ℝ => avg1 2 (nF j) (z + t₁ • direction 1)) := by
      ext t₁
      simp_rw [H, Real.norm_of_nonneg (hnF_nonneg j _)]
      rfl
    rw [h_eq] at hleft
    exact hleft
  have hint_avg2 : ∀ (j : ℕ) (x : Space),
      IntegrableOn (fun t₀ => avg2 (nF j) (x + t₀ • direction 0)) I1 volume := by
    intro j x
    let H : ℝ × (ℝ × ℝ) → ℝ :=
      fun p => nF j (x + p.1 • direction 0 + p.2.1 • direction 1 + p.2.2 • direction 2)
    have hH_cont : Continuous H := by dsimp [H]; fun_prop
    have hH_int : Integrable H
        ((volume.restrict I1).prod ((volume.restrict I1).prod (volume.restrict I1))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod,
        ← Measure.volume_eq_prod]
      exact hH_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    have hleft := hH_int.integral_norm_prod_left
    have h_eq : (fun t₀ : ℝ => ∫ q : ℝ × ℝ, ‖H (t₀, q)‖
        ∂((volume.restrict I1).prod (volume.restrict I1))) =
        (fun t₀ : ℝ => avg2 (nF j) (x + t₀ • direction 0)) := by
      ext t₀
      have hH_norm : ∀ q : ℝ × ℝ, ‖H (t₀, q)‖ = H (t₀, q) :=
        fun q => Real.norm_of_nonneg (hnF_nonneg j _)
      simp_rw [hH_norm]
      have ht₀_cont : Continuous (fun q : ℝ × ℝ => H (t₀, q)) :=
        hH_cont.comp (continuous_const.prodMk continuous_id)
      have ht₀_int : IntegrableOn (fun q : ℝ × ℝ => H (t₀, q)) (I1 ×ˢ I1) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact ht₀_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      unfold IntegrableOn at ht₀_int
      rw [← Measure.prod_restrict] at ht₀_int
      exact integral_prod (fun q : ℝ × ℝ => H (t₀, q)) ht₀_int
    rw [h_eq] at hleft
    exact hleft
  have hstep2 : ∀ (j : ℕ) (y : Space),
      avg1 1 (nF j) y ≤ avg2 (nF j) y + avg2 (nF (j + 1)) y := by
    intro j y
    calc
      avg1 1 (nF j) y
        ≤ ∫ t₁ in I1, (avg1 2 (nF j) (y + t₁ • direction 1) +
            avg1 2 (nF (j + 1)) (y + t₁ • direction 1)) := by
          refine setIntegral_mono (hint1 j 1 y)
            ((hint_avg1_2 j y).add (hint_avg1_2 (j + 1) y)) (fun t₁ => ?_)
          exact norm_iteratedFDeriv_le_add_setIntegral hf j 2 (y + t₁ • direction 1)
      _ = avg2 (nF j) y + avg2 (nF (j + 1)) y :=
          integral_add (hint_avg1_2 j y) (hint_avg1_2 (j + 1) y)
  have hstep12 : ∀ (j : ℕ) (y : Space),
      nF j y ≤ avg2 (nF j) y + 2 * avg2 (nF (j + 1)) y + avg2 (nF (j + 2)) y := by
    intro j y
    have h1 := norm_iteratedFDeriv_le_add_setIntegral hf j 1 y
    have h2a := hstep2 j y
    have h2b := hstep2 (j + 1) y
    change nF j y ≤ avg1 1 (nF j) y + avg1 1 (nF (j + 1)) y at h1
    linarith
  have hstep3 : ∀ (j : ℕ) (x : Space),
      avg1 0 (nF j) x ≤ avg3 (nF j) x + 2 * avg3 (nF (j + 1)) x + avg3 (nF (j + 2)) x := by
    intro j x
    have hint_rhs : IntegrableOn
        (fun t₀ => avg2 (nF j) (x + t₀ • direction 0) +
          2 * avg2 (nF (j + 1)) (x + t₀ • direction 0) +
          avg2 (nF (j + 2)) (x + t₀ • direction 0)) I1 volume :=
      ((hint_avg2 j x).add ((hint_avg2 (j + 1) x).const_mul 2)).add (hint_avg2 (j + 2) x)
    calc
      avg1 0 (nF j) x
        ≤ ∫ t₀ in I1, (avg2 (nF j) (x + t₀ • direction 0) +
            2 * avg2 (nF (j + 1)) (x + t₀ • direction 0) +
            avg2 (nF (j + 2)) (x + t₀ • direction 0)) :=
          setIntegral_mono (hint1 j 0 x) hint_rhs (fun t₀ => hstep12 j (x + t₀ • direction 0))
      _ = (∫ t₀ in I1, (avg2 (nF j) (x + t₀ • direction 0) +
            2 * avg2 (nF (j + 1)) (x + t₀ • direction 0))) + avg3 (nF (j + 2)) x :=
          integral_add ((hint_avg2 j x).add ((hint_avg2 (j + 1) x).const_mul 2))
            (hint_avg2 (j + 2) x)
      _ = avg3 (nF j) x + 2 * avg3 (nF (j + 1)) x + avg3 (nF (j + 2)) x := by
          rw [integral_add (hint_avg2 j x) ((hint_avg2 (j + 1) x).const_mul 2),
            integral_const_mul]
  let I_sq : ℕ → ℝ := fun j => ∫ z : Space, (nF j z) ^ 2
  let M : ℝ := 4 + (1 / 2) * I_sq 0 + (3 / 2) * I_sq 1 + (3 / 2) * I_sq 2 + (1 / 2) * I_sq 3
  have hM_bound : ∀ x : Space, ‖f x‖ ≤ M := by
    intro x
    have h0 : ‖f x‖ = nF 0 x := norm_iteratedFDeriv_zero.symm
    have h1 := norm_iteratedFDeriv_le_add_setIntegral hf 0 0 x
    change nF 0 x ≤ avg1 0 (nF 0) x + avg1 0 (nF 1) x at h1
    have h3a := hstep3 0 x
    have h3b := hstep3 1 x
    have hb0 := triple_setIntegral_le_half_add_integral_sq (hnF_cont 0) (hL2 0 (by omega)) x
    have hb1 := triple_setIntegral_le_half_add_integral_sq (hnF_cont 1) (hL2 1 (by omega)) x
    have hb2 := triple_setIntegral_le_half_add_integral_sq (hnF_cont 2) (hL2 2 (by omega)) x
    have hb3 := triple_setIntegral_le_half_add_integral_sq (hnF_cont 3) (hL2 3 (by omega)) x
    change avg3 (nF 0) x ≤ (1 / 2) * I_sq 0 + 1 / 2 at hb0
    change avg3 (nF 1) x ≤ (1 / 2) * I_sq 1 + 1 / 2 at hb1
    change avg3 (nF 2) x ≤ (1 / 2) * I_sq 2 + 1 / 2 at hb2
    change avg3 (nF 3) x ≤ (1 / 2) * I_sq 3 + 1 / 2 at hb3
    dsimp only [M]
    linarith
  have hint0 : Integrable (fun x => ‖f x‖ ^ 2) volume := by
    simpa only [nF, norm_iteratedFDeriv_zero] using hL2 0 (by omega)
  refine (hint0.const_mul M).mono' (hf.continuous.norm.pow 3).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), pow_succ']
  exact mul_le_mul_of_nonneg_right (hM_bound x) (sq_nonneg _)

/-- For a `ClassicalFlow` on `Ico 0 T`, the spatial `L³` density `‖u t ·‖³` is integrable on `Space`
at every time `t ∈ Ico 0 T`. -/
theorem ClassicalFlow.integrable_cube
    {u : Velocity} {pressure : Pressure} {T : ℝ}
    (hflow : ClassicalFlow u pressure (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Integrable (fun x => ‖u t x‖ ^ 3) volume :=
  integrable_cube_of_contDiff_l2_derivs (hflow.contDiff_slice ht)
    (fun j _ => hflow.integrable_norm_iteratedFDeriv_sq ht j)


end CriticalFlow
