-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Inside.Neighborhood

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Inside

open Real Propagation

def TimeSlab (J : Set ℝ) : Prop := J = Icc (-1) 0 ∨ J = Ico (-1) 0

/-- The active sub-slab `{t ∈ J | s ≤ t}`. -/
def slabFrom (J : Set ℝ) (s : ℝ) : Set ℝ := J ∩ Ici s

theorem TimeSlab.convex_slabFrom {J : Set ℝ} (hJ : TimeSlab J) (s : ℝ) :
    Convex ℝ (slabFrom J s) := by
  rcases hJ with rfl | rfl
  · exact (convex_Icc (-1) 0).inter (convex_Ici s)
  · exact (convex_Ico (-1) 0).inter (convex_Ici s)

theorem TimeSlab.slabFrom_subset_Icc {J : Set ℝ} (hJ : TimeSlab J) (s : ℝ) :
    slabFrom J s ⊆ Icc (-1) 0 := by
  intro t ht
  rcases hJ with rfl | rfl
  · exact ht.1
  · exact Ico_subset_Icc_self ht.1

/-- A closed subinterval of prescribed length `Δt ≤ 1/4` inside `slabFrom J s` on one side
of `t₀ ∈ slabFrom J s`, valid uniformly for both `J = Icc (-1) 0` and `J = Ico (-1) 0`. -/
theorem TimeSlab.exists_oneSided_Icc {J : Set ℝ} (hJ : TimeSlab J) {s t₀ Δt : ℝ}
    (hs_lo : -(3 / 4 : ℝ) ≤ s) (hs_hi : s ≤ -(1 / 2 : ℝ))
    (ht₀ : t₀ ∈ slabFrom J s) (hΔ_pos : 0 < Δt) (hΔ_le : Δt ≤ 1 / 4) :
    ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ = Δt ∧ Icc t₁ t₂ ⊆ slabFrom J s ∧
      ∀ t ∈ Icc t₁ t₂, |t - t₀| ≤ Δt := by
  have hs_t₀ : s ≤ t₀ := ht₀.2
  by_cases hback : s + Δt ≤ t₀
  · refine ⟨t₀ - Δt, t₀, by linarith, by ring, ?_, ?_⟩
    · intro t ht
      rcases ht with ⟨ht1, ht2⟩
      refine ⟨?_, show s ≤ t by linarith⟩
      rcases hJ with rfl | rfl
      · exact ⟨by linarith, le_trans ht2 ht₀.1.2⟩
      · exact ⟨by linarith, lt_of_le_of_lt ht2 ht₀.1.2⟩
    · intro t ht
      rcases ht with ⟨ht1, ht2⟩
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  · have hfwd : t₀ < s + Δt := lt_of_not_ge hback
    refine ⟨t₀, t₀ + Δt, by linarith, by ring, ?_, ?_⟩
    · intro t ht
      rcases ht with ⟨ht1, ht2⟩
      have ht_lt_zero : t < 0 := by linarith
      refine ⟨?_, show s ≤ t by linarith⟩
      rcases hJ with rfl | rfl
      · exact ⟨by linarith, ht_lt_zero.le⟩
      · exact ⟨by linarith, ht_lt_zero⟩
    · intro t ht
      rcases ht with ⟨ht1, ht2⟩
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Continuity on `slabFrom J s` together with an interior derivative bound `‖deriv A t‖ ≤ D₁`
on `Ioo s 0` yields the global Lipschitz bound on `slabFrom J s` (both `Icc` and `Ico`). -/
theorem TimeSlab.lipschitz_of_interior_deriv_le {J : Set ℝ} (hJ : TimeSlab J) {s D₁ : ℝ}
    (_ : 0 ≤ D₁) {A : ℝ → Space}
    (hcont : ContinuousOn A (slabFrom J s))
    (hdiff : ∀ t ∈ Ioo s 0, DifferentiableAt ℝ A t ∧ ‖deriv A t‖ ≤ D₁) :
    ∀ t₁ ∈ slabFrom J s, ∀ t₂ ∈ slabFrom J s, ‖A t₁ - A t₂‖ ≤ D₁ * |t₁ - t₂| := by
  have haux : ∀ a ∈ slabFrom J s, ∀ b ∈ slabFrom J s, a < b → ‖A b - A a‖ ≤ D₁ * (b - a) := by
    intro a ha b hb hab
    have ha_ge : s ≤ a := ha.2
    have hb_le : b ≤ 0 := (hJ.slabFrom_subset_Icc s hb).2
    have hsub_slab : Icc a b ⊆ slabFrom J s :=
      (hJ.convex_slabFrom s).ordConnected.out ha hb
    have hstep : ∀ τ ∈ Ioo a b, ‖A b - A τ‖ ≤ D₁ * (b - τ) := by
      intro τ hτ
      have hτb_sub : Icc τ b ⊆ slabFrom J s :=
        Subset.trans (Icc_subset_Icc hτ.1.le le_rfl) hsub_slab
      refine norm_image_sub_le_of_norm_deriv_right_le_segment (f' := deriv A)
        (hcont.mono hτb_sub) (fun t ht => ?_) (fun t ht => ?_) b ⟨hτ.2.le, le_rfl⟩
      · have ht_ioo : t ∈ Ioo s 0 := ⟨by linarith [ht.1, hτ.1], by linarith [ht.2]⟩
        exact (hdiff t ht_ioo).1.hasDerivAt.hasDerivWithinAt
      · have ht_ioo : t ∈ Ioo s 0 := ⟨by linarith [ht.1, hτ.1], by linarith [ht.2]⟩
        exact (hdiff t ht_ioo).2
    have hne : (𝓝[>] a).NeBot := nhdsGT_neBot a
    have hcont_a : ContinuousWithinAt A (Ioi a) a :=
      ((hcont.mono hsub_slab a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self).mono_of_mem_nhdsWithin
        (Ioo_mem_nhdsGT hab)
    have hlim_lhs : Tendsto (fun τ => ‖A b - A τ‖) (𝓝[>] a) (𝓝 ‖A b - A a‖) :=
      ((tendsto_const_nhds.sub hcont_a).norm)
    have hlim_rhs : Tendsto (fun τ => D₁ * (b - τ)) (𝓝[>] a) (𝓝 (D₁ * (b - a))) :=
      ((Continuous.tendsto (by fun_prop : Continuous fun τ : ℝ => D₁ * (b - τ)) a).mono_left
        nhdsWithin_le_nhds)
    have hev : ∀ᶠ τ in 𝓝[>] a, ‖A b - A τ‖ ≤ D₁ * (b - τ) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) hstep
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  intro t₁ ht₁ t₂ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · rw [norm_sub_rev, abs_of_neg (sub_neg.2 hlt), neg_sub]
    exact haux t₁ ht₁ t₂ ht₂ hlt
  · simp
  · rw [abs_of_pos (sub_pos.2 hgt)]
    exact haux t₂ ht₂ t₁ ht₁ hgt

/-- Positive absolute upper-bound constant for `l^3 * spatialKernel y l x`. -/
def bumpUpperConst : ℝ := 8 / volume.real (closedBall (0 : Space) 1)

theorem bumpUpperConst_pos : 0 < bumpUpperConst := by
  unfold bumpUpperConst
  have hpos : 0 < volume.real (closedBall (0 : Space) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0 : Space) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  exact div_pos (by norm_num) hpos

theorem contDiff_spatialKernel (y : Space) (l : ℝ) : ContDiff ℝ ∞ (spatialKernel y l) :=
  (bumpAt y l).contDiff_normed

theorem spatialKernel_nonneg (y : Space) (l : ℝ) (x : Space) : 0 ≤ spatialKernel y l x :=
  (bumpAt y l).nonneg_normed x

theorem integrable_spatialKernel (y : Space) (l : ℝ) : Integrable (spatialKernel y l) volume :=
  (bumpAt y l).integrable_normed

theorem integral_spatialKernel (y : Space) (l : ℝ) : ∫ x, spatialKernel y l x = 1 :=
  (bumpAt y l).integral_normed

theorem support_spatialKernel {y : Space} {l : ℝ} (hl : 0 < l) :
    Function.support (spatialKernel y l) = ball y l := by
  have hrOut : (bumpAt y l).rOut = l := by simp [bumpAt, hl]
  rw [spatialKernel, ContDiffBump.support_normed_eq, hrOut]

theorem spatialKernel_eq_zero_of_notMem_ball {y : Space} {l : ℝ} (hl : 0 < l)
    {x : Space} (hx : x ∉ ball y l) : spatialKernel y l x = 0 := by
  rw [← support_spatialKernel hl, Function.mem_support, not_not] at hx
  exact hx

theorem setIntegral_ball_spatialKernel {y : Space} {l : ℝ} (hl : 0 < l) :
    ∫ x in ball y l, spatialKernel y l x = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => spatialKernel_eq_zero_of_notMem_ball hl hx), integral_spatialKernel]

theorem spatialKernel_le {y : Space} {l : ℝ} (hl : 0 < l) (x : Space) :
    spatialKernel y l x ≤ bumpUpperConst / l ^ 3 := by
  have hfin : Module.finrank ℝ Space = 3 := by simp [Space]
  have hrOut : (bumpAt y l).rOut = l := by simp [bumpAt, hl]
  have hrIn : (bumpAt y l).rIn = l / 2 := by simp [bumpAt, hl]
  have hle : (bumpAt y l).rOut ≤ 2 * (bumpAt y l).rIn := by
    rw [hrOut, hrIn]
    linarith
  have hbound := (bumpAt y l).normed_le_div_measure_closedBall_rOut volume 2 hle x
  rw [spatialKernel]
  refine hbound.trans_eq ?_
  rw [hrOut, Measure.addHaar_real_closedBall' volume y hl.le, hfin]
  unfold bumpUpperConst
  ring

/-- Every vector in `Space` expands in the three coordinate unit vectors `direction i`. -/
theorem space_eq_sum_direction (h : Space) : h = ∑ i : Fin 3, h i • direction i := by
  ext j
  simp [direction, Pi.single_apply]

/-- The operator norm of `fderiv ℝ f x` is dominated by `√(gradSq f x)`. -/
theorem norm_fderiv_le_sqrt_gradSq (f : Space → Space) (x : Space) :
    ‖fderiv ℝ f x‖ ≤ Real.sqrt (gradSq f x) := by
  have hnn : 0 ≤ Real.sqrt (gradSq f x) := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun h => ?_
  conv_lhs => rw [space_eq_sum_direction h]
  rw [map_sum]
  calc ‖∑ i : Fin 3, fderiv ℝ f x (h i • direction i)‖
      ≤ ∑ i : Fin 3, ‖fderiv ℝ f x (h i • direction i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, |h i| * ‖dx f i x‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ContinuousLinearMap.map_smul, norm_smul, Real.norm_eq_abs, dx]
    _ ≤ Real.sqrt (∑ i : Fin 3, |h i| ^ 2) * Real.sqrt (∑ i : Fin 3, ‖dx f i x‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |h i|) (fun i => ‖dx f i x‖)
    _ = Real.sqrt (gradSq f x) * ‖h‖ := by
        rw [mul_comm, gradSq, EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs]

/-- First-derivative bound `√(gradSq f) ≤ D` on `ball y l` implies Lipschitz difference bound
`‖f x - f y‖ ≤ D * ‖x - y‖` throughout `ball y l`. -/
theorem norm_sub_le_of_sqrt_gradSq_le {f : Space → Space} {y : Space} {l D : ℝ}
    (hdiff : ∀ x ∈ ball y l, DifferentiableAt ℝ f x)
    (hgrad : ∀ x ∈ ball y l, Real.sqrt (gradSq f x) ≤ D)
    {x : Space} (hx : x ∈ ball y l) (hl : 0 < l) :
    ‖f x - f y‖ ≤ D * ‖x - y‖ :=
  (convex_ball y l).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z hz => (norm_fderiv_le_sqrt_gradSq f z).trans (hgrad z hz))
    (mem_ball_self hl) hx

theorem integrable_spatialKernel_smul {f : Space → Space} {y : Space} {l : ℝ}
    (hl : 0 < l) (hf : ContinuousOn f (closedBall y l)) :
    Integrable (fun x => spatialKernel y l x • f x) volume := by
  have hg_on : IntegrableOn (fun x => spatialKernel y l x • f x) (closedBall y l) volume :=
    ((contDiff_spatialKernel y l).continuous.continuousOn.smul hf).integrableOn_compact
      (isCompact_closedBall y l)
  have hg_eq : (closedBall y l).indicator (fun x => spatialKernel y l x • f x) =
      fun x => spatialKernel y l x • f x := by
    ext x
    by_cases hx : x ∈ closedBall y l
    · simp [hx]
    · have hxb : x ∉ ball y l := fun h => hx (ball_subset_closedBall h)
      simp [hx, spatialKernel_eq_zero_of_notMem_ball hl hxb]
  rw [← hg_eq]
  exact (integrable_indicator_iff measurableSet_closedBall).2 hg_on

theorem integrable_spatialKernel_mul {g : Space → ℝ} {y : Space} {l : ℝ}
    (hl : 0 < l) (hg : ContinuousOn g (closedBall y l)) :
    Integrable (fun x => spatialKernel y l x * g x) volume := by
  have hg_on : IntegrableOn (fun x => spatialKernel y l x * g x) (closedBall y l) volume :=
    ((contDiff_spatialKernel y l).continuous.continuousOn.mul hg).integrableOn_compact
      (isCompact_closedBall y l)
  have hg_eq : (closedBall y l).indicator (fun x => spatialKernel y l x * g x) =
      fun x => spatialKernel y l x * g x := by
    ext x
    by_cases hx : x ∈ closedBall y l
    · simp [hx]
    · have hxb : x ∉ ball y l := fun h => hx (ball_subset_closedBall h)
      simp [hx, spatialKernel_eq_zero_of_notMem_ball hl hxb]
  rw [← hg_eq]
  exact (integrable_indicator_iff measurableSet_closedBall).2 hg_on

/-- Uniform bound on `spatialAverage g y l` from a pointwise bound `‖g x‖ ≤ ε` on `ball y l`. -/
theorem norm_spatialAverage_le {g : Space → Space} {y : Space} {l ε : ℝ}
    (hl : 0 < l) (_ : 0 ≤ ε) (hg : ContinuousOn g (closedBall y l))
    (hbound : ∀ x ∈ ball y l, ‖g x‖ ≤ ε) :
    ‖spatialAverage g y l‖ ≤ ε := by
  have hsub_eq : spatialAverage g y l = ∫ x in ball y l, spatialKernel y l x • g x := by
    unfold spatialAverage
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [spatialKernel_eq_zero_of_notMem_ball hl hx]).symm
  rw [hsub_eq]
  calc ‖∫ x in ball y l, spatialKernel y l x • g x‖
      ≤ ∫ x in ball y l, ‖spatialKernel y l x • g x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in ball y l, spatialKernel y l x * ‖g x‖ := by
        refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (spatialKernel_nonneg y l x)]
    _ ≤ ∫ x in ball y l, spatialKernel y l x * ε := by
        refine setIntegral_mono_on
          (integrable_spatialKernel_mul hl hg.norm).integrableOn
          ((integrable_spatialKernel y l).mul_const ε).integrableOn
          measurableSet_ball fun x hx => ?_
        exact mul_le_mul_of_nonneg_left (hbound x hx) (spatialKernel_nonneg y l x)
    _ = ε := by
        rw [integral_mul_const, setIntegral_ball_spatialKernel hl, one_mul]

/-- If `√(gradSq f) ≤ D` on `ball y l`, then `spatialAverage f y l` stays within `D * l` of `f y`. -/
theorem norm_spatialAverage_sub_le {f : Space → Space} {y : Space} {l D : ℝ}
    (hl : 0 < l) (hD : 0 ≤ D) (hf_cont : ContinuousOn f (closedBall y l))
    (hf_diff : ∀ x ∈ ball y l, DifferentiableAt ℝ f x)
    (hf_grad : ∀ x ∈ ball y l, Real.sqrt (gradSq f x) ≤ D) :
    ‖spatialAverage f y l - f y‖ ≤ D * l := by
  have hint_f : Integrable (fun x => spatialKernel y l x • f x) volume :=
    integrable_spatialKernel_smul hl hf_cont
  have hint_c : Integrable (fun x => spatialKernel y l x • f y) volume :=
    (integrable_spatialKernel y l).smul_const (f y)
  have hfy : ∫ x, spatialKernel y l x • f y = f y :=
    (bumpAt y l).integral_normed_smul volume (f y)
  have hdiff_eq : spatialAverage f y l - f y =
      ∫ x in ball y l, spatialKernel y l x • (f x - f y) := by
    unfold spatialAverage
    conv_lhs => rw [← hfy, ← integral_sub hint_f hint_c]
    have h1 : (fun x => spatialKernel y l x • f x - spatialKernel y l x • f y) =
        fun x => spatialKernel y l x • (f x - f y) := by
      ext x
      rw [smul_sub]
    rw [h1]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [spatialKernel_eq_zero_of_notMem_ball hl hx]).symm
  rw [hdiff_eq]
  have hint_norm : IntegrableOn (fun x => spatialKernel y l x * ‖f x - f y‖) (ball y l) volume :=
    (integrable_spatialKernel_mul hl (hf_cont.sub continuousOn_const).norm).integrableOn
  calc ‖∫ x in ball y l, spatialKernel y l x • (f x - f y)‖
      ≤ ∫ x in ball y l, ‖spatialKernel y l x • (f x - f y)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in ball y l, spatialKernel y l x * ‖f x - f y‖ := by
        refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (spatialKernel_nonneg y l x)]
    _ ≤ ∫ x in ball y l, spatialKernel y l x * (D * l) := by
        refine setIntegral_mono_on hint_norm
          ((integrable_spatialKernel y l).mul_const (D * l)).integrableOn
          measurableSet_ball fun x hx => ?_
        have hmv := norm_sub_le_of_sqrt_gradSq_le hf_diff hf_grad hx hl
        have hxy : ‖x - y‖ ≤ l := (mem_ball.1 hx).le
        exact mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left hxy hD))
          (spatialKernel_nonneg y l x)
    _ = D * l := by
        rw [integral_mul_const, setIntegral_ball_spatialKernel hl, one_mul]

theorem jensen_excess_slice {f : Space → Space} {y : Space} {l b η : ℝ}
    (hl : 0 < l) (_ : 0 ≤ b) (hη : 0 ≤ η)
    (hf_cont : ContinuousOn f (closedBall y l))
    (havg : b + η ≤ ‖spatialAverage f y l‖) :
    (η ^ 3 / bumpUpperConst) * l ^ 3 ≤
      ∫ x in ball y l, Regular.excess f b x ^ 3 := by
  set E : Space → ℝ := fun x => max (‖f x‖ - b) 0
  have hE_nn : ∀ x, 0 ≤ E x := fun _ => le_max_right _ _
  have hE_cont : ContinuousOn E (closedBall y l) :=
    (by fun_prop : Continuous fun t : ℝ => max t 0).comp_continuousOn
      (hf_cont.norm.sub continuousOn_const)
  have havg_ball : spatialAverage f y l = ∫ x in ball y l, spatialKernel y l x • f x := by
    unfold spatialAverage
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [spatialKernel_eq_zero_of_notMem_ball hl hx]).symm
  have h1 : b + η ≤ ∫ x in ball y l, spatialKernel y l x * ‖f x‖ := by
    calc b + η
        ≤ ‖spatialAverage f y l‖ := havg
      _ = ‖∫ x in ball y l, spatialKernel y l x • f x‖ := by rw [havg_ball]
      _ ≤ ∫ x in ball y l, ‖spatialKernel y l x • f x‖ := norm_integral_le_integral_norm _
      _ = ∫ x in ball y l, spatialKernel y l x * ‖f x‖ := by
          refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (spatialKernel_nonneg y l x)]
  have hint_Kb : IntegrableOn (fun x => spatialKernel y l x * b) (ball y l) volume :=
    ((integrable_spatialKernel y l).mul_const b).integrableOn
  have hint_KE : IntegrableOn (fun x => spatialKernel y l x * E x) (ball y l) volume :=
    (integrable_spatialKernel_mul hl hE_cont).integrableOn
  have h2 : η ≤ ∫ x in ball y l, spatialKernel y l x * E x := by
    have hle : ∫ x in ball y l, spatialKernel y l x * ‖f x‖ ≤
        b + ∫ x in ball y l, spatialKernel y l x * E x := by
      calc ∫ x in ball y l, spatialKernel y l x * ‖f x‖
          ≤ ∫ x in ball y l, (spatialKernel y l x * b + spatialKernel y l x * E x) := by
            refine setIntegral_mono_on
              (integrable_spatialKernel_mul hl hf_cont.norm).integrableOn
              (hint_Kb.add hint_KE) measurableSet_ball fun x _ => ?_
            have hfx : ‖f x‖ ≤ b + E x := by
              dsimp [E]
              linarith [le_max_left (‖f x‖ - b) 0]
            calc spatialKernel y l x * ‖f x‖
                ≤ spatialKernel y l x * (b + E x) :=
                  mul_le_mul_of_nonneg_left hfx (spatialKernel_nonneg y l x)
              _ = spatialKernel y l x * b + spatialKernel y l x * E x := mul_add _ _ _
        _ = (∫ x in ball y l, spatialKernel y l x * b) +
              ∫ x in ball y l, spatialKernel y l x * E x :=
            integral_add hint_Kb hint_KE
        _ = b + ∫ x in ball y l, spatialKernel y l x * E x := by
            rw [integral_mul_const, setIntegral_ball_spatialKernel hl, one_mul]
    linarith
  have hint_Kη3 : IntegrableOn (fun x => spatialKernel y l x * η ^ 3) (ball y l) volume :=
    ((integrable_spatialKernel y l).mul_const (η ^ 3)).integrableOn
  have hint_Klin : IntegrableOn
      (fun x => 3 * η ^ 2 * (spatialKernel y l x * E x - spatialKernel y l x * η))
      (ball y l) volume :=
    ((hint_KE.sub ((integrable_spatialKernel y l).mul_const η).integrableOn).const_mul (3 * η ^ 2))
  have hint_KE3 : IntegrableOn (fun x => spatialKernel y l x * E x ^ 3) (ball y l) volume :=
    (integrable_spatialKernel_mul hl (hE_cont.pow 3)).integrableOn
  have hint_E3 : IntegrableOn (fun x => E x ^ 3) (ball y l) volume :=
    ((hE_cont.pow 3).integrableOn_compact (isCompact_closedBall y l)).mono_set
      ball_subset_closedBall
  have h3 : η ^ 3 ≤ ∫ x in ball y l, spatialKernel y l x * E x ^ 3 := by
    have hpt : ∀ x, spatialKernel y l x * η ^ 3 +
        3 * η ^ 2 * (spatialKernel y l x * E x - spatialKernel y l x * η) ≤
        spatialKernel y l x * E x ^ 3 := by
      intro x
      have hcubic : η ^ 3 + 3 * η ^ 2 * (E x - η) ≤ E x ^ 3 := by
        have hident : E x ^ 3 - (η ^ 3 + 3 * η ^ 2 * (E x - η)) =
            (E x - η) ^ 2 * (E x + 2 * η) := by ring
        have hnn : 0 ≤ (E x - η) ^ 2 * (E x + 2 * η) :=
          mul_nonneg (sq_nonneg _) (by linarith [hE_nn x])
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcubic (spatialKernel_nonneg y l x)
      linarith
    have hint_lhs := integral_add hint_Kη3 hint_Klin
    have hmono : ∫ x in ball y l, (spatialKernel y l x * η ^ 3 +
        3 * η ^ 2 * (spatialKernel y l x * E x - spatialKernel y l x * η)) ≤
        ∫ x in ball y l, spatialKernel y l x * E x ^ 3 :=
      setIntegral_mono_on (hint_Kη3.add hint_Klin) hint_KE3 measurableSet_ball
        (fun x _ => hpt x)
    rw [hint_lhs] at hmono
    have heval1 : ∫ x in ball y l, spatialKernel y l x * η ^ 3 = η ^ 3 := by
      rw [integral_mul_const, setIntegral_ball_spatialKernel hl, one_mul]
    have heval2 : 0 ≤ ∫ x in ball y l,
        3 * η ^ 2 * (spatialKernel y l x * E x - spatialKernel y l x * η) := by
      rw [integral_const_mul,
        integral_sub hint_KE ((integrable_spatialKernel y l).mul_const η).integrableOn,
        integral_mul_const, setIntegral_ball_spatialKernel hl, one_mul]
      exact mul_nonneg (by positivity) (sub_nonneg.2 h2)
    linarith
  have h4 : (η ^ 3 / bumpUpperConst) * l ^ 3 ≤ ∫ x in ball y l, E x ^ 3 := by
    have hle : ∫ x in ball y l, spatialKernel y l x * E x ^ 3 ≤
        (bumpUpperConst / l ^ 3) * ∫ x in ball y l, E x ^ 3 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_KE3 (hint_E3.const_mul _) measurableSet_ball fun x _ => ?_
      exact mul_le_mul_of_nonneg_right (spatialKernel_le hl x) (pow_nonneg (hE_nn x) 3)
    have hK_pos : 0 < bumpUpperConst := bumpUpperConst_pos
    have hl3_pos : 0 < l ^ 3 := pow_pos hl 3
    have hmul : η ^ 3 ≤ (bumpUpperConst / l ^ 3) * ∫ x in ball y l, E x ^ 3 := h3.trans hle
    rw [div_mul_eq_mul_div, le_div_iff₀ hl3_pos] at hmul
    rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos]
    linarith
  exact h4

end Inside
end CriticalFlow
