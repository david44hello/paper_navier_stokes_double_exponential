-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Definitions

@[expose] public section
noncomputable section

namespace CriticalFlow.Truncation

open MeasureTheory Set Filter Metric ContinuousAlternatingMap
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Convolution

/-! # Solenoidal bounded truncation via Euclidean flux two-form pullback averaging

This module formalizes Section 2.1 of the manuscript: given a smooth solenoidal
vector field `f : Space → Space` in `L²` and threshold `a > 0` with tail energy
`H = tailEnergy f a`, we construct a measurable bounded vector field `fLow = solenoidalTrunc f a`
by averaging the pullbacks of the Euclidean flux two-form of `f` under `Φ_z(x) = x + ρ(x) z`
over `z ∈ B_{1/2}(0)`, where `ρ(x)` is the distance to the good set `G = {M(|f|) ≤ 2a}` of the
centered Hardy–Littlewood maximal function.
-/

/-! ## Basic dimension, norm, and `L³` tail lemmas on `Space` -/

lemma finrank_space : Module.finrank ℝ Space = 3 := by
  simp [Space]

lemma space_norm_sq (v : Space) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma norm_direction (i : Fin 3) : ‖direction i‖ = 1 := by
  have hsq : ‖direction i‖ ^ 2 = 1 := by
    rw [space_norm_sq]
    fin_cases i <;> simp [direction, EuclideanSpace.single]
  nlinarith [norm_nonneg (direction i)]

lemma space_basis_decomp (v : Space) :
    v = v 0 • direction 0 + v 1 • direction 1 + v 2 • direction 2 := by
  ext i
  fin_cases i <;> simp [direction, EuclideanSpace.single]

lemma tailEnergy_nonneg (f : Space → Space) (a : ℝ) : 0 ≤ tailEnergy f a :=
  integral_nonneg fun _ => sq_nonneg _

/-- If `‖f‖₃ ≤ M` (expressed via `cubeMass f univ ≤ M ^ 3`) and `a > 0`, then
`tailEnergy f a ≤ M ^ 3 / a`. -/
theorem tailEnergy_le_cubeMass_div {f : Space → Space} {a M : ℝ}
    (hf_meas : Measurable f) (hf3 : Integrable (fun x => ‖f x‖ ^ 3) volume)
    (hM : cubeMass f univ ≤ M ^ 3) (ha : 0 < a) :
    tailEnergy f a ≤ M ^ 3 / a := by
  rw [le_div_iff₀ ha]
  unfold tailEnergy energy
  rw [← integral_mul_const]
  have hs : MeasurableSet {x : Space | a < ‖f x‖} :=
    measurableSet_lt measurable_const hf_meas.norm
  have hdom : IntegrableOn (fun x => ‖f x‖ ^ 2 * a) {x : Space | a < ‖f x‖} volume := by
    refine hf3.integrableOn.mono' (hf_meas.norm.pow_const 2 |>.mul_const a).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x (hx : a < ‖f x‖)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖f x‖]
  have h1 : ∫ x in {x : Space | a < ‖f x‖}, ‖f x‖ ^ 2 * a ≤
      ∫ x in {x : Space | a < ‖f x‖}, ‖f x‖ ^ 3 := by
    refine setIntegral_mono_on hdom hf3.integrableOn hs fun x hx => ?_
    have hx' : a < ‖f x‖ := hx
    nlinarith [sq_nonneg ‖f x‖]
  have h2 : ∫ x in {x : Space | a < ‖f x‖}, ‖f x‖ ^ 3 ≤ cubeMass f univ := by
    unfold cubeMass
    exact setIntegral_mono_set hf3.integrableOn (Eventually.of_forall fun x => by positivity)
      (Eventually.of_forall fun x _ => mem_univ x)
  exact h1.trans (h2.trans hM)

/-! ## Centered Hardy–Littlewood maximal function and the good set -/

/-- Centered Hardy–Littlewood maximal function of `‖f ·‖`, valued in `ℝ≥0∞`. -/
def maximalFunction (f : Space → Space) (x : Space) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ENNReal.ofReal ‖f y‖

/-- The good set `G = {x : M(|f|)(x) ≤ 2a}` of the centered maximal function. -/
def goodSet (f : Space → Space) (a : ℝ) : Set Space :=
  {x | maximalFunction f x ≤ ENNReal.ofReal (2 * a)}

/-- Distance `ρ(x) = dist(x, G)` to the good set `G = goodSet f a`. -/
def goodDist (f : Space → Space) (a : ℝ) (x : Space) : ℝ :=
  infDist x (goodSet f a)

lemma setLAverage_ball_of_continuous {f : Space → Space} (hf : Continuous f) (x : Space)
    {r : ℝ} (_hr : 0 < r) :
    (⨍⁻ y in ball x r, ENNReal.ofReal ‖f y‖) =
      (volume (ball x r))⁻¹ * ENNReal.ofReal (∫ y in ball x r, ‖f y‖) := by
  rw [setLAverage_eq, div_eq_mul_inv, mul_comm]
  congr 1
  have hint : IntegrableOn (fun y => ‖f y‖) (ball x r) volume :=
    (hf.norm.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => norm_nonneg _)).symm

lemma integral_ball_shift {f : Space → Space} (x : Space) (r : ℝ) :
    (∫ y in ball x r, ‖f y‖) = ∫ z in ball (0 : Space) r, ‖f (x + z)‖ := by
  have hpre : (fun z : Space => x + z) ⁻¹' ball x r = ball (0 : Space) r := by
    ext z
    simp [dist_eq_norm]
  have hmp : MeasurePreserving (fun z : Space => x + z) volume volume :=
    measurePreserving_add_left volume x
  rw [← hpre]
  exact (hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x)
    (fun y => ‖f y‖) (ball x r)).symm

lemma continuous_integral_ball {f : Space → Space} (hf : Continuous f) {r : ℝ} (_hr : 0 < r) :
    Continuous (fun x : Space => ∫ y in ball x r, ‖f y‖) := by
  have hfn : (fun x : Space => ∫ y in ball x r, ‖f y‖) =
      fun x : Space => ∫ z in ball (0 : Space) r, ‖f (x + z)‖ :=
    funext fun x => integral_ball_shift x r
  rw [hfn, continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ w ∈ closedBall x₀ (r + 1), ‖f w‖ ≤ M :=
    (isCompact_closedBall x₀ (r + 1)).exists_bound_of_continuousOn hf.continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (hf.comp (continuous_const.add continuous_id')).norm.aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    apply hM
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball, dist_zero_right] at hz
    calc ‖x + z - x₀‖ = ‖(x - x₀) + z‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + r := by linarith
      _ = r + 1 := add_comm _ _
  · exact integrableOn_const (hs := measure_ball_lt_top.ne)
  · exact Eventually.of_forall fun z =>
      ((hf.comp (continuous_id'.add continuous_const)).norm).continuousAt

/-- For continuous `f`, `goodSet f a` is closed. -/
theorem isClosed_goodSet {f : Space → Space} (hf : Continuous f) (a : ℝ) :
    IsClosed (goodSet f a) := by
  have hEq : goodSet f a =
      ⋂ (r : ℝ) (_ : 0 < r),
        {x : Space | (volume (ball (0 : Space) r))⁻¹ *
          ENNReal.ofReal (∫ y in ball x r, ‖f y‖) ≤ ENNReal.ofReal (2 * a)} := by
    ext x
    simp only [goodSet, maximalFunction, mem_ofPred_eq, iSup_le_iff, mem_iInter]
    refine forall_congr' fun r => forall_congr' fun hr => ?_
    have hvol : volume (ball x r) = volume (ball (0 : Space) r) := by
      rw [Measure.addHaar_ball volume x hr.le, Measure.addHaar_ball volume 0 hr.le]
    rw [setLAverage_ball_of_continuous hf x hr, hvol]
  rw [hEq]
  refine isClosed_iInter fun r => isClosed_iInter fun hr => ?_
  have hpos : volume (ball (0 : Space) r) ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have htop : volume (ball (0 : Space) r) ≠ ⊤ := measure_ball_lt_top.ne
  have hfin : ENNReal.ofReal (2 * a) * volume (ball (0 : Space) r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  have hset : {x : Space | (volume (ball (0 : Space) r))⁻¹ *
        ENNReal.ofReal (∫ y in ball x r, ‖f y‖) ≤ ENNReal.ofReal (2 * a)} =
      {x : Space | ∫ y in ball x r, ‖f y‖ ≤
        (ENNReal.ofReal (2 * a) * volume (ball (0 : Space) r)).toReal} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [ENNReal.inv_mul_le_iff hpos htop, mul_comm (volume _),
      ENNReal.ofReal_le_iff_le_toReal hfin]
  rw [hset]
  exact isClosed_le (continuous_integral_ball hf hr) continuous_const

/-- On `goodSet f a` (with `0 ≤ a`), a continuous vector field satisfies `‖f x‖ ≤ 2 * a`. -/
theorem norm_le_on_goodSet {f : Space → Space} (hf : Continuous f) {a : ℝ} (_ha : 0 ≤ a)
    {x : Space} (hx : x ∈ goodSet f a) : ‖f x‖ ≤ 2 * a := by
  by_contra! hlt
  let ε := (‖f x‖ - 2 * a) / 2
  have hε_def : ε = (‖f x‖ - 2 * a) / 2 := rfl
  have hε : 0 < ε := by linarith
  have hcont : ContinuousAt (fun y => ‖f y‖) x := hf.norm.continuousAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1 hcont ε hε
  have hball_pos : 0 < volume (ball x r) := measure_ball_pos volume x hr_pos
  have hball_top : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have havg : ⨍⁻ y in ball x r, ENNReal.ofReal ‖f y‖ ≤ ENNReal.ofReal (2 * a) :=
    (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) => ⨍⁻ y in ball x r, ENNReal.ofReal ‖f y‖)
      r hr_pos).trans hx
  have hlow : ENNReal.ofReal (2 * a + ε) ≤ ⨍⁻ y in ball x r, ENNReal.ofReal ‖f y‖ := by
    rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (Or.inl hball_pos.ne') (Or.inl hball_top)]
    calc ENNReal.ofReal (2 * a + ε) * volume (ball x r)
        = ∫⁻ _ in ball x r, ENNReal.ofReal (2 * a + ε) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal ‖f y‖ := by
            refine setLIntegral_mono (by fun_prop) fun y hy => ?_
            apply ENNReal.ofReal_le_ofReal
            have hdist : |‖f y‖ - ‖f x‖| < ε := by
              simpa [Real.dist_eq] using hr hy
            have hsub := neg_lt_of_abs_lt hdist
            linarith
  have hcontra : ENNReal.ofReal (2 * a + ε) ≤ ENNReal.ofReal (2 * a) := hlow.trans havg
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcontra
  linarith

/-- Weak-type maximal estimate on the complement of `goodSet f a` in terms of `tailEnergy f a`:
`|Gᶜ| ≤ 125 * tailEnergy f a / a ^ 2`. -/
theorem measure_compl_goodSet_le {f : Space → Space} (hf : Continuous f)
    (hf2 : MemLp f 2 volume) {a : ℝ} (ha : 0 < a) :
    volume (goodSet f a)ᶜ ≤ ENNReal.ofReal (125 * tailEnergy f a / a ^ 2) := by
  let g : Space → ℝ≥0∞ :=
    {z : Space | a < ‖f z‖}.indicator (fun z => ENNReal.ofReal (‖f z‖ ^ 2))
  have hs_meas : MeasurableSet {z : Space | a < ‖f z‖} :=
    measurableSet_lt measurable_const hf.measurable.norm
  have hg_meas : Measurable g :=
    (hf.measurable.norm.pow_const 2).ennreal_ofReal.indicator hs_meas
  have hg_lintegral : ∫⁻ y, g y = ENNReal.ofReal (tailEnergy f a) := by
    unfold g tailEnergy energy
    rw [lintegral_indicator hs_meas]
    have hint : IntegrableOn (fun z => ‖f z‖ ^ 2) {z : Space | a < ‖f z‖} volume :=
      hf2.norm.integrable_sq.integrableOn
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hpt : ∀ y : Space,
      ENNReal.ofReal ‖f y‖ ≤ ENNReal.ofReal a + g y / ENNReal.ofReal a := by
    intro y
    by_cases hy : a < ‖f y‖
    · have hgy : g y = ENNReal.ofReal (‖f y‖ ^ 2) := indicator_of_mem hy _
      rw [hgy, ← ENNReal.ofReal_div_of_pos ha]
      refine le_add_of_le_right (ENNReal.ofReal_le_ofReal ?_)
      rw [le_div_iff₀ ha]
      nlinarith [sq_nonneg ‖f y‖]
    · have hy' : ‖f y‖ ≤ a := not_lt.1 hy
      exact (ENNReal.ofReal_le_ofReal hy').trans le_self_add
  have hex : ∀ x ∈ (goodSet f a)ᶜ, ∃ r : ℝ, 0 < r ∧
      ENNReal.ofReal (a ^ 2) * volume (ball x r) ≤ ∫⁻ y in ball x r, g y := by
    intro x hx
    have hx' : ¬ (maximalFunction f x ≤ ENNReal.ofReal (2 * a)) := hx
    rw [not_le, maximalFunction, lt_iSup_iff] at hx'
    obtain ⟨r, hr⟩ := hx'
    rw [lt_iSup_iff] at hr
    obtain ⟨hr_pos, havg⟩ := hr
    have hball_pos : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr_pos).ne'
    have hball_top : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (Or.inl hball_pos) (Or.inl hball_top)] at havg
    have hint_le : ∫⁻ y in ball x r, ENNReal.ofReal ‖f y‖ ≤
        ENNReal.ofReal a * volume (ball x r) + (∫⁻ y in ball x r, g y) / ENNReal.ofReal a := by
      calc ∫⁻ y in ball x r, ENNReal.ofReal ‖f y‖
          ≤ ∫⁻ y in ball x r, (ENNReal.ofReal a + g y / ENNReal.ofReal a) :=
            lintegral_mono hpt
        _ = (∫⁻ _ in ball x r, ENNReal.ofReal a) +
              ∫⁻ y in ball x r, g y * (ENNReal.ofReal a)⁻¹ := by
            simp_rw [div_eq_mul_inv]
            exact lintegral_add_left measurable_const _
        _ = ENNReal.ofReal a * volume (ball x r) +
              (∫⁻ y in ball x r, g y) / ENNReal.ofReal a := by
            rw [setLIntegral_const, lintegral_mul_const _ hg_meas, div_eq_mul_inv]
    have h2a : ENNReal.ofReal (2 * a) * volume (ball x r) =
        ENNReal.ofReal a * volume (ball x r) + ENNReal.ofReal a * volume (ball x r) := by
      rw [← add_mul, ← ENNReal.ofReal_add ha.le ha.le, two_mul]
    have hlt' := havg.trans_le hint_le
    rw [h2a] at hlt'
    have hfin : ENNReal.ofReal a * volume (ball x r) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball_top
    have hsub : ENNReal.ofReal a * volume (ball x r) ≤
        (∫⁻ y in ball x r, g y) / ENNReal.ofReal a :=
      ((ENNReal.add_lt_add_iff_left hfin).1 hlt').le
    refine ⟨r, hr_pos, ?_⟩
    have ha_ne0 : ENNReal.ofReal a ≠ 0 := by positivity
    have ha_netop : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl ha_ne0) (Or.inl ha_netop)] at hsub
    calc ENNReal.ofReal (a ^ 2) * volume (ball x r)
        = (ENNReal.ofReal a * volume (ball x r)) * ENNReal.ofReal a := by
            rw [sq, ENNReal.ofReal_mul ha.le]; ring
      _ ≤ ∫⁻ y in ball x r, g y := hsub
  classical
  let rad : Space → ℝ := fun x => if hx : x ∈ (goodSet f a)ᶜ then (hex x hx).choose else 0
  have hrad_pos : ∀ x ∈ (goodSet f a)ᶜ, 0 < rad x := by
    intro x hx
    simp only [rad, hx, ↓reduceDIte]
    exact (hex x hx).choose_spec.1
  have hrad_est : ∀ x ∈ (goodSet f a)ᶜ,
      ENNReal.ofReal (a ^ 2) * volume (ball x (rad x)) ≤ ∫⁻ y in ball x (rad x), g y := by
    intro x hx
    simp only [rad, hx, ↓reduceDIte]
    exact (hex x hx).choose_spec.2
  have hv1_pos : 0 < volume (ball (0 : Space) 1) := measure_ball_pos volume 0 zero_lt_one
  have hv1_top : volume (ball (0 : Space) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hv1_real_pos : 0 < (volume (ball (0 : Space) 1)).toReal :=
    ENNReal.toReal_pos hv1_pos.ne' hv1_top
  let R : ℝ := max 1 (tailEnergy f a / (a ^ 2 * (volume (ball (0 : Space) 1)).toReal))
  have hrad_le : ∀ x ∈ (goodSet f a)ᶜ, rad x ≤ R := by
    intro x hx
    by_cases h1 : rad x ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h1' : 1 < rad x := not_le.1 h1
      refine le_trans ?_ (le_max_right _ _)
      have hpos : 0 < rad x := hrad_pos x hx
      have hvol : volume (ball x (rad x)) =
          ENNReal.ofReal (rad x ^ 3) * volume (ball (0 : Space) 1) := by
        rw [Measure.addHaar_ball volume x hpos.le, finrank_space]
      have hbound : ENNReal.ofReal (a ^ 2) *
          (ENNReal.ofReal (rad x ^ 3) * volume (ball (0 : Space) 1)) ≤
          ENNReal.ofReal (tailEnergy f a) := by
        calc ENNReal.ofReal (a ^ 2) *
              (ENNReal.ofReal (rad x ^ 3) * volume (ball (0 : Space) 1))
            = ENNReal.ofReal (a ^ 2) * volume (ball x (rad x)) := by rw [hvol]
          _ ≤ ∫⁻ y in ball x (rad x), g y := hrad_est x hx
          _ ≤ ∫⁻ y, g y := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (tailEnergy f a) := hg_lintegral
      have hrew : ENNReal.ofReal (a ^ 2 * rad x ^ 3 * (volume (ball (0 : Space) 1)).toReal) ≤
          ENNReal.ofReal (tailEnergy f a) := by
        have hLHS : ENNReal.ofReal (a ^ 2 * rad x ^ 3 * (volume (ball (0 : Space) 1)).toReal) =
            ENNReal.ofReal (a ^ 2) *
              (ENNReal.ofReal (rad x ^ 3) * volume (ball (0 : Space) 1)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal hv1_top, mul_assoc]
        rwa [hLHS]
      rw [ENNReal.ofReal_le_ofReal_iff (tailEnergy_nonneg f a)] at hrew
      have hr3 : rad x ≤ rad x ^ 3 := by
        nlinarith [sq_nonneg (rad x - 1)]
      have hden_pos : 0 < a ^ 2 * (volume (ball (0 : Space) 1)).toReal := by positivity
      calc rad x ≤ rad x ^ 3 := hr3
        _ ≤ tailEnergy f a / (a ^ 2 * (volume (ball (0 : Space) 1)).toReal) := by
            rw [le_div_iff₀ hden_pos]
            nlinarith
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      (goodSet f a)ᶜ id rad R hrad_le 5 (by norm_num)
  have hu_cnt : u.Countable :=
    hu_disj.countable_of_isOpen (fun x _ => isOpen_ball)
      (fun x hx => nonempty_ball.2 (hrad_pos x (hu_sub hx)))
  have : Countable u := hu_cnt.to_subtype
  have hcov : (goodSet f a)ᶜ ⊆ ⋃ x : u, ball x.1 (5 * rad x.1) := by
    intro x hx
    obtain ⟨b, hb_u, hb_sub⟩ := hu_cov x hx
    exact mem_iUnion.2 ⟨⟨b, hb_u⟩, hb_sub (mem_ball_self (hrad_pos x hx))⟩
  have h5 : ∀ x : u, volume (ball x.1 (5 * rad x.1)) = 125 * volume (ball x.1 (rad x.1)) := by
    intro x
    have hpos : 0 < rad x.1 := hrad_pos x.1 (hu_sub x.2)
    rw [Measure.addHaar_ball volume x.1 (by positivity : 0 ≤ 5 * rad x.1),
      Measure.addHaar_ball volume x.1 hpos.le, finrank_space]
    have hpow : (5 * rad x.1) ^ 3 = (125 : ℝ) * rad x.1 ^ 3 := by ring
    rw [hpow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    norm_num
  have hsum_est : ENNReal.ofReal (a ^ 2) * ∑' x : u, volume (ball x.1 (rad x.1)) ≤
      ENNReal.ofReal (tailEnergy f a) := by
    rw [← ENNReal.tsum_mul_left]
    calc ∑' x : u, ENNReal.ofReal (a ^ 2) * volume (ball x.1 (rad x.1))
        ≤ ∑' x : u, ∫⁻ y in ball x.1 (rad x.1), g y := by
          gcongr with x
          exact hrad_est x.1 (hu_sub x.2)
      _ = ∫⁻ y in (⋃ x : u, ball x.1 (rad x.1)), g y := by
          refine (lintegral_iUnion (fun x => measurableSet_ball) ?_ g).symm
          intro i j hij
          exact hu_disj i.2 j.2 (Subtype.coe_ne_coe.2 hij)
      _ ≤ ∫⁻ y, g y := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (tailEnergy f a) := hg_lintegral
  have ha2_ne0 : ENNReal.ofReal (a ^ 2) ≠ 0 := by positivity
  have ha2_top : ENNReal.ofReal (a ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum_le : ∑' x : u, volume (ball x.1 (rad x.1)) ≤
      ENNReal.ofReal (tailEnergy f a) / ENNReal.ofReal (a ^ 2) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl ha2_ne0) (Or.inl ha2_top), mul_comm]
    exact hsum_est
  calc volume (goodSet f a)ᶜ
      ≤ volume (⋃ x : u, ball x.1 (5 * rad x.1)) := measure_mono hcov
    _ ≤ ∑' x : u, volume (ball x.1 (5 * rad x.1)) := measure_iUnion_le _
    _ = ∑' x : u, 125 * volume (ball x.1 (rad x.1)) := by simp_rw [h5]
    _ = 125 * ∑' x : u, volume (ball x.1 (rad x.1)) := ENNReal.tsum_mul_left
    _ ≤ 125 * (ENNReal.ofReal (tailEnergy f a) / ENNReal.ofReal (a ^ 2)) := by gcongr
    _ = ENNReal.ofReal (125 * tailEnergy f a / a ^ 2) := by
        rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ha)]
        have h125 : (125 : ℝ≥0∞) = ENNReal.ofReal 125 := by norm_num
        rw [h125, ← ENNReal.ofReal_mul (by positivity), mul_div_assoc']

/-- The good set `goodSet f a` is nonempty whenever `f` is continuous, in `L²`, and `a > 0`. -/
theorem goodSet_nonempty {f : Space → Space} (hf : Continuous f)
    (hf2 : MemLp f 2 volume) {a : ℝ} (ha : 0 < a) :
    (goodSet f a).Nonempty := by
  have hv1_pos : 0 < volume (ball (0 : Space) 1) := measure_ball_pos volume 0 zero_lt_one
  have hv1_top : volume (ball (0 : Space) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hv1_rpos : 0 < (volume (ball (0 : Space) 1)).toReal :=
    ENNReal.toReal_pos hv1_pos.ne' hv1_top
  let B : ℝ := 125 * tailEnergy f a / a ^ 2
  have hB_nn : 0 ≤ B := by
    have := tailEnergy_nonneg f a
    positivity
  let R : ℝ := max 1 (B / (volume (ball (0 : Space) 1)).toReal + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_gt : B < R ^ 3 * (volume (ball (0 : Space) 1)).toReal := by
    have hR_le3 : R ≤ R ^ 3 := by nlinarith [sq_nonneg (R - 1)]
    have hRB : B / (volume (ball (0 : Space) 1)).toReal + 1 ≤ R := le_max_right _ _
    have h1 : B + (volume (ball (0 : Space) 1)).toReal ≤
        R * (volume (ball (0 : Space) 1)).toReal := by
      have := mul_le_mul_of_nonneg_right hRB hv1_rpos.le
      rwa [add_mul, div_mul_cancel₀ _ hv1_rpos.ne', one_mul] at this
    nlinarith
  have hball_gt : volume (goodSet f a)ᶜ < volume (ball (0 : Space) R) := by
    calc volume (goodSet f a)ᶜ
        ≤ ENNReal.ofReal B := measure_compl_goodSet_le hf hf2 ha
      _ < ENNReal.ofReal (R ^ 3 * (volume (ball (0 : Space) 1)).toReal) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hR_gt
      _ = volume (ball (0 : Space) R) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hv1_top,
            Measure.addHaar_ball volume 0 hR_pos.le, finrank_space]
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsub : ball (0 : Space) R ⊆ (goodSet f a)ᶜ := by simp [hne]
  exact (measure_mono hsub).not_gt hball_gt

/-! ## Euclidean volume three-form, flux two-form, and pullback calculus -/

/-- Continuous alternating `2`-form on `Space = ℝ³`. -/
abbrev TwoForm := Space [⋀^Fin 2]→L[ℝ] ℝ

/-- Continuous alternating `3`-form on `Space = ℝ³`. -/
abbrev ThreeForm := Space [⋀^Fin 3]→L[ℝ] ℝ

/-- Standard orthonormal basis of `Space = ℝ³`. -/
def spaceBasis : OrthonormalBasis (Fin 3) ℝ Space := EuclideanSpace.basisFun (Fin 3) ℝ

lemma spaceBasis_apply (i : Fin 3) : spaceBasis i = direction i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [spaceBasis, EuclideanSpace.basisFun_apply, direction, EuclideanSpace.single]

lemma spaceBasis_coe : (⇑spaceBasis.toBasis : Fin 3 → Space) = direction :=
  funext spaceBasis_apply

lemma spaceBasis_repr_apply (v : Space) (i : Fin 3) :
    spaceBasis.toBasis.repr v i = v i := rfl

/-- Standard 3D cross product on `Space`. -/
def crossProduct (u w : Space) : Space :=
  !₂[u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

lemma contDiff_crossProduct {u w : Space → Space} {n : WithTop ℕ∞}
    (hu : ContDiff ℝ n u) (hw : ContDiff ℝ n w) :
    ContDiff ℝ n (fun y => crossProduct (u y) (w y)) := by
  have hcu : ∀ j : Fin 3, ContDiff ℝ n (fun y => u y j) := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).comp hu
  have hcw : ∀ j : Fin 3, ContDiff ℝ n (fun y => w y j) := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).comp hw
  have hpi : ContDiff ℝ n (fun y : Space =>
      ![u y 1 * w y 2 - u y 2 * w y 1,
        u y 2 * w y 0 - u y 0 * w y 2,
        u y 0 * w y 1 - u y 1 * w y 0]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · dsimp only [Matrix.cons_val_zero]
      exact ((hcu 1).mul (hcw 2)).sub ((hcu 2).mul (hcw 1))
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ((hcu 2).mul (hcw 0)).sub ((hcu 0).mul (hcw 2))
    · change ContDiff ℝ n (fun y => u y 0 * w y 1 - u y 1 * w y 0)
      exact ((hcu 0).mul (hcw 1)).sub ((hcu 1).mul (hcw 0))
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

lemma norm_crossProduct_le (u w : Space) : ‖crossProduct u w‖ ≤ ‖u‖ * ‖w‖ := by
  have hsq : ‖crossProduct u w‖ ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, space_norm_sq, space_norm_sq, space_norm_sq]
    have h0 : crossProduct u w 0 = u 1 * w 2 - u 2 * w 1 := rfl
    have h1 : crossProduct u w 1 = u 2 * w 0 - u 0 * w 2 := rfl
    have h2 : crossProduct u w 2 = u 0 * w 1 - u 1 * w 0 := rfl
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (u 0 * w 0 + u 1 * w 1 + u 2 * w 2)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Algebraic alternating Euclidean volume `3`-form `det(v₀, v₁, v₂)`. -/
def volumeAlt : Space [⋀^Fin 3]→ₗ[ℝ] ℝ := spaceBasis.toBasis.det

lemma volumeAlt_apply (m : Fin 3 → Space) :
    volumeAlt m = inner ℝ (m 0) (crossProduct (m 1) (m 2)) := by
  rw [volumeAlt, Module.Basis.det_apply, Matrix.det_fin_three]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, spaceBasis.toBasis.toMatrix_apply,
    spaceBasis_repr_apply]
  have h0 : crossProduct (m 1) (m 2) 0 = m 1 1 * m 2 2 - m 1 2 * m 2 1 := rfl
  have h1 : crossProduct (m 1) (m 2) 1 = m 1 2 * m 2 0 - m 1 0 * m 2 2 := rfl
  have h2 : crossProduct (m 1) (m 2) 2 = m 1 0 * m 2 1 - m 1 1 * m 2 0 := rfl
  rw [h0, h1, h2]
  ring

lemma norm_volumeAlt_le (m : Fin 3 → Space) :
    ‖volumeAlt m‖ ≤ 1 * ∏ i : Fin 3, ‖m i‖ := by
  rw [volumeAlt_apply, one_mul, Fin.prod_univ_three, Real.norm_eq_abs]
  calc |inner ℝ (m 0) (crossProduct (m 1) (m 2))|
      ≤ ‖m 0‖ * ‖crossProduct (m 1) (m 2)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖m 0‖ * (‖m 1‖ * ‖m 2‖) :=
        mul_le_mul_of_nonneg_left (norm_crossProduct_le (m 1) (m 2)) (norm_nonneg _)
    _ = ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := (mul_assoc _ _ _).symm

/-- Continuous Euclidean volume `3`-form on `Space`. -/
def volumeForm : ThreeForm :=
  volumeAlt.mkContinuous 1 norm_volumeAlt_le

@[simp]
lemma volumeForm_apply (m : Fin 3 → Space) :
    volumeForm m = inner ℝ (m 0) (crossProduct (m 1) (m 2)) :=
  volumeAlt_apply m

@[simp]
lemma volumeForm_direction : volumeForm direction = 1 := by
  rw [← spaceBasis_coe]
  exact spaceBasis.toBasis.det_self

attribute [irreducible] volumeForm

/-- Any continuous `3`-form on `Space = ℝ³` vanishes iff its evaluation on `direction` vanishes. -/
lemma threeForm_eq_zero_iff (β : ThreeForm) : β = 0 ↔ β direction = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h
    ext m
    rw [← spaceBasis_coe] at h
    have hzero : β.toAlternatingMap = 0 :=
      (AlternatingMap.map_basis_eq_zero_iff spaceBasis.toBasis β.toAlternatingMap).1 h
    exact DFunLike.congr_fun hzero m

/-- The flux two-form of a vector field `f : Space → Space`, defined as the contraction
(interior product `ι_{f(x)} vol`) of the Euclidean volume three-form by `f(x)`. -/
def fluxForm (f : Space → Space) (x : Space) : TwoForm :=
  volumeForm.curryLeft (f x)

@[simp]
lemma fluxForm_apply (f : Space → Space) (x : Space) (v : Fin 2 → Space) :
    fluxForm f x v = inner ℝ (f x) (crossProduct (v 0) (v 1)) := by
  simp [fluxForm]

/-- Basis pairs `(e₁, e₂), (e₂, e₀), (e₀, e₁)` dual to the standard basis under `fluxForm`. -/
def dualBasisPair : Fin 3 → (Fin 2 → Space)
  | 0 => ![direction 1, direction 2]
  | 1 => ![direction 2, direction 0]
  | 2 => ![direction 0, direction 1]

lemma crossProduct_dualBasisPair (i : Fin 3) :
    crossProduct (dualBasisPair i 0) (dualBasisPair i 1) = direction i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [dualBasisPair, crossProduct, direction, EuclideanSpace.single]

/-- Linear map recovering a vector in `Space` from its flux `2`-form. -/
def vectorOfTwoFormLinear : TwoForm →ₗ[ℝ] Space where
  toFun α := WithLp.toLp 2 (fun i : Fin 3 => α (dualBasisPair i))
  map_add' α β := by ext i; simp
  map_smul' c α := by ext i; simp

lemma norm_vectorOfTwoFormLinear_le (α : TwoForm) :
    ‖vectorOfTwoFormLinear α‖ ≤ 2 * ‖α‖ := by
  have hcoord : ∀ i : Fin 3, (α (dualBasisPair i)) ^ 2 ≤ ‖α‖ ^ 2 := by
    intro i
    have hle : |α (dualBasisPair i)| ≤ ‖α‖ := by
      have h1 := α.le_opNorm (dualBasisPair i)
      have hprod : ∏ j : Fin 2, ‖dualBasisPair i j‖ = 1 := by
        fin_cases i <;> simp [Fin.prod_univ_two, dualBasisPair, norm_direction]
      simpa [Real.norm_eq_abs, hprod] using h1
    exact sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg α)])
  have hsq : ‖vectorOfTwoFormLinear α‖ ^ 2 ≤ (2 * ‖α‖) ^ 2 := by
    rw [space_norm_sq, mul_pow]
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    simp only [vectorOfTwoFormLinear, LinearMap.coe_mk, AddHom.coe_mk]
    nlinarith [sq_nonneg ‖α‖]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Continuous linear map identifying a `2`-form on `Space = ℝ³` with its flux vector in `Space`. -/
def vectorOfTwoFormCLM : TwoForm →L[ℝ] Space :=
  vectorOfTwoFormLinear.mkContinuous 2 norm_vectorOfTwoFormLinear_le

@[simp]
lemma vectorOfTwoFormCLM_apply (α : TwoForm) (i : Fin 3) :
    vectorOfTwoFormCLM α i = α (dualBasisPair i) := rfl

@[simp]
theorem vectorOfTwoForm_curryLeft (v : Space) :
    vectorOfTwoFormCLM (volumeForm.curryLeft v) = v := by
  ext i
  rw [vectorOfTwoFormCLM_apply, curryLeft_apply_apply, volumeForm_apply]
  have hcons0 : Matrix.vecCons v (dualBasisPair i) 0 = v := rfl
  have hcons1 : Matrix.vecCons v (dualBasisPair i) 1 = dualBasisPair i 0 := rfl
  have hcons2 : Matrix.vecCons v (dualBasisPair i) 2 = dualBasisPair i 1 := rfl
  rw [hcons0, hcons1, hcons2, crossProduct_dualBasisPair, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;>
    simp [dotProduct, direction, EuclideanSpace.single]

@[simp]
theorem curryLeft_vectorOfTwoForm (α : TwoForm) :
    volumeForm.curryLeft (vectorOfTwoFormCLM α) = α := by
  have hswap : ∀ (β : TwoForm) (u w : Space), β ![w, u] = - β ![u, w] := by
    intro β u w
    have h := β.map_perm ![u, w] (Equiv.swap 0 1)
    have hvec : (![u, w] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![w, u] := by
      ext l; fin_cases l <;> rfl
    rw [hvec, Equiv.Perm.sign_swap (by decide)] at h
    simpa using h
  have hsame : ∀ (β : TwoForm) (u : Space), β ![u, u] = 0 := by
    intro β u
    exact β.map_eq_zero_of_eq ![u, u] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl Fin.zero_ne_one
  have h01 : (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction 0, direction 1] =
      α ![direction 0, direction 1] := by
    change (vectorOfTwoFormCLM (volumeForm.curryLeft (vectorOfTwoFormCLM α))) 2 =
      α (dualBasisPair 2)
    rw [vectorOfTwoForm_curryLeft, vectorOfTwoFormCLM_apply]
  have h12 : (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction 1, direction 2] =
      α ![direction 1, direction 2] := by
    change (vectorOfTwoFormCLM (volumeForm.curryLeft (vectorOfTwoFormCLM α))) 0 =
      α (dualBasisPair 0)
    rw [vectorOfTwoForm_curryLeft, vectorOfTwoFormCLM_apply]
  have h20 : (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction 2, direction 0] =
      α ![direction 2, direction 0] := by
    change (vectorOfTwoFormCLM (volumeForm.curryLeft (vectorOfTwoFormCLM α))) 1 =
      α (dualBasisPair 1)
    rw [vectorOfTwoForm_curryLeft, vectorOfTwoFormCLM_apply]
  have hbasis : ∀ j k : Fin 3,
      (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction j, direction k] =
        α ![direction j, direction k] := by
    intro j k
    fin_cases j <;> fin_cases k
    · change (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction 0, direction 0] =
        α ![direction 0, direction 0]
      rw [hsame, hsame]
    · exact h01
    · change (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction 0, direction 2] =
        α ![direction 0, direction 2]
      rw [hswap _ (direction 2) (direction 0), hswap α (direction 2) (direction 0), h20]
    · change (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction 1, direction 0] =
        α ![direction 1, direction 0]
      rw [hswap _ (direction 0) (direction 1), hswap α (direction 0) (direction 1), h01]
    · change (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction 1, direction 1] =
        α ![direction 1, direction 1]
      rw [hsame, hsame]
    · exact h12
    · exact h20
    · change (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction 2, direction 1] =
        α ![direction 2, direction 1]
      rw [hswap _ (direction 1) (direction 2), hswap α (direction 1) (direction 2), h12]
    · change (volumeForm.curryLeft (vectorOfTwoFormCLM α)) ![direction 2, direction 2] =
        α ![direction 2, direction 2]
      rw [hsame, hsame]
  ext m
  have hm : m = ![m 0, m 1] := by ext l; fin_cases l <;> rfl
  rw [hm]
  let β : TwoForm := volumeForm.curryLeft (vectorOfTwoFormCLM α) - α
  suffices hβ : β ![m 0, m 1] = 0 by
    simpa [β, sub_eq_zero] using hβ
  have hβ_dir : ∀ j k : Fin 3, β ![direction j, direction k] = 0 := by
    intro j k; simp [β, hbasis j k]
  have expand0 : ∀ w : Space, (∀ j : Fin 3, β ![direction j, w] = 0) → β ![m 0, w] = 0 := by
    intro w hw
    have h0 := space_basis_decomp (m 0)
    have hadd : ∀ u₁ u₂ : Space, β ![u₁ + u₂, w] = β ![u₁, w] + β ![u₂, w] := by
      intro u₁ u₂
      change (β.curryLeft (u₁ + u₂)) ![w] = (β.curryLeft u₁) ![w] + (β.curryLeft u₂) ![w]
      simp
    have hsmul : ∀ (c : ℝ) (u : Space), β ![c • u, w] = c * β ![u, w] := by
      intro c u
      change (β.curryLeft (c • u)) ![w] = c * (β.curryLeft u) ![w]
      simp
    rw [h0, hadd, hadd, hsmul, hsmul, hsmul, hw 0, hw 1, hw 2]
    ring
  refine expand0 (m 1) fun j => ?_
  rw [hswap β (m 1) (direction j)]
  have h1 := space_basis_decomp (m 1)
  have hadd : ∀ u₁ u₂ : Space, β ![u₁ + u₂, direction j] =
      β ![u₁, direction j] + β ![u₂, direction j] := by
    intro u₁ u₂
    change (β.curryLeft (u₁ + u₂)) ![direction j] =
      (β.curryLeft u₁) ![direction j] + (β.curryLeft u₂) ![direction j]
    simp
  have hsmul : ∀ (c : ℝ) (u : Space), β ![c • u, direction j] = c * β ![u, direction j] := by
    intro c u
    change (β.curryLeft (c • u)) ![direction j] = c * (β.curryLeft u) ![direction j]
    simp
  rw [h1, hadd, hadd, hsmul, hsmul, hsmul, hβ_dir 0 j, hβ_dir 1 j, hβ_dir 2 j]
  ring

/-- The exterior derivative of the flux `2`-form evaluated on `(e₀, e₁, e₂)` equals `divV f`. -/
theorem extDeriv_fluxForm_apply_direction {f : Space → Space} {x : Space}
    (hf : DifferentiableAt ℝ f x) :
    extDeriv (fluxForm f) x direction = divV f x := by
  have hη : DifferentiableAt ℝ (fluxForm f) x :=
    volumeForm.curryLeft.differentiableAt.comp x hf
  rw [extDeriv_apply hη direction, Fin.sum_univ_three]
  have h0 : (0 : Fin 3).removeNth direction = dualBasisPair 0 := by
    ext l; fin_cases l <;> rfl
  have h1 : (1 : Fin 3).removeNth direction = ![direction 0, direction 2] := by
    ext l; fin_cases l <;> rfl
  have h2 : (2 : Fin 3).removeNth direction = dualBasisPair 2 := by
    ext l; fin_cases l <;> rfl
  rw [h0, h1, h2]
  have hfn0 : (fun y => fluxForm f y (dualBasisPair 0)) = fun y => f y 0 := by
    funext y
    change vectorOfTwoFormCLM (volumeForm.curryLeft (f y)) 0 = f y 0
    rw [vectorOfTwoForm_curryLeft]
  have hfn1 : (fun y => fluxForm f y ![direction 0, direction 2]) = fun y => -(f y 1) := by
    funext y
    have h := (fluxForm f y).map_perm (dualBasisPair 1) (Equiv.swap 0 1)
    have hvec : (dualBasisPair 1 ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![direction 0, direction 2] := by
      ext l; fin_cases l <;> rfl
    rw [hvec, Equiv.Perm.sign_swap (by decide)] at h
    have hval : fluxForm f y (dualBasisPair 1) = f y 1 := by
      change vectorOfTwoFormCLM (volumeForm.curryLeft (f y)) 1 = f y 1
      rw [vectorOfTwoForm_curryLeft]
    simpa [hval] using h
  have hfn2 : (fun y => fluxForm f y (dualBasisPair 2)) = fun y => f y 2 := by
    funext y
    change vectorOfTwoFormCLM (volumeForm.curryLeft (f y)) 2 = f y 2
    rw [vectorOfTwoForm_curryLeft]
  rw [hfn0, hfn1, hfn2]
  have hcoord : ∀ i : Fin 3,
      fderiv ℝ (fun y : Space => f y i) x (direction i) = dx f i x i := by
    intro i
    let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hvi : HasFDerivAt (fun y : Space => f y i) (proj.comp (fderiv ℝ f x)) x :=
      proj.hasFDerivAt.comp x hf.hasFDerivAt
    rw [hvi.fderiv]
    rfl
  have hneg1 : fderiv ℝ (fun y : Space => -(f y 1)) x (direction 1) = - dx f 1 x 1 := by
    let proj1 : Space →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
    have hv1 : HasFDerivAt (fun y : Space => -(f y 1)) (-(proj1.comp (fderiv ℝ f x))) x :=
      (proj1.hasFDerivAt.comp x hf.hasFDerivAt).neg
    rw [hv1.fderiv]
    change -(dx f 1 x 1) = - dx f 1 x 1
    rfl
  rw [hcoord 0, hneg1, hcoord 2]
  unfold divV
  rw [Fin.sum_univ_three]
  norm_num

/-- A differentiable vector field `f` has closed flux `2`-form at `x` iff `divV f x = 0`. -/
theorem extDeriv_fluxForm_eq_zero_iff {f : Space → Space} {x : Space}
    (hf : DifferentiableAt ℝ f x) :
    extDeriv (fluxForm f) x = 0 ↔ divV f x = 0 := by
  rw [threeForm_eq_zero_iff, extDeriv_fluxForm_apply_direction hf]

/-- Pullback of a differential `2`-form `η` on `Space` under a map `Φ : Space → Space`. -/
def pullbackTwoForm (Φ : Space → Space) (η : Space → TwoForm) (x : Space) : TwoForm :=
  (η (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x)

/-- Smoothness of the vector field dual to the pulled-back flux `2`-form `Φ* (fluxForm f)`. -/
theorem contDiff_vectorOfPullback {f Φ : Space → Space}
    (hf : ContDiff ℝ ∞ f) (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (fun y => vectorOfTwoFormCLM (pullbackTwoForm Φ (fluxForm f) y)) := by
  have hΦ' : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
  have hfΦ : ContDiff ℝ ∞ (fun y => f (Φ y)) := hf.comp hΦ
  have hpi : ContDiff ℝ ∞ (fun y : Space => fun i : Fin 3 =>
      vectorOfTwoFormCLM (pullbackTwoForm Φ (fluxForm f) y) i) := by
    rw [contDiff_pi]
    intro i
    have heq : (fun y : Space => vectorOfTwoFormCLM (pullbackTwoForm Φ (fluxForm f) y) i) =
        fun y : Space => inner ℝ (f (Φ y))
          (crossProduct (fderiv ℝ Φ y (dualBasisPair i 0))
            (fderiv ℝ Φ y (dualBasisPair i 1))) := by
      funext y
      change volumeForm (Matrix.vecCons (f (Φ y)) (⇑(fderiv ℝ Φ y) ∘ dualBasisPair i)) = _
      rw [volumeForm_apply]
      rfl
    rw [heq]
    have hL0 : ContDiff ℝ ∞ (fun y => fderiv ℝ Φ y (dualBasisPair i 0)) :=
      (ContinuousLinearMap.apply ℝ Space (dualBasisPair i 0)).contDiff.comp hΦ'
    have hL1 : ContDiff ℝ ∞ (fun y => fderiv ℝ Φ y (dualBasisPair i 1)) :=
      (ContinuousLinearMap.apply ℝ Space (dualBasisPair i 1)).contDiff.comp hΦ'
    exact hfΦ.inner ℝ (contDiff_crossProduct hL0 hL1)
  have hEq : (fun y => vectorOfTwoFormCLM (pullbackTwoForm Φ (fluxForm f) y)) =
      fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i => vectorOfTwoFormCLM (pullbackTwoForm Φ (fluxForm f) y) i) := by
    funext y; ext i; rfl
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

/-- If `f` is smooth with `divV f = 0` and `Φ` is smooth, then the vector field dual to the
pulled-back flux `2`-form `Φ* (fluxForm f)` has pointwise zero divergence everywhere. -/
theorem divV_vectorOfPullback_eq_zero {f Φ : Space → Space}
    (hf : ContDiff ℝ ∞ f) (hdiv : ∀ y, divV f y = 0) (hΦ : ContDiff ℝ ∞ Φ) (x : Space) :
    divV (fun y => vectorOfTwoFormCLM (pullbackTwoForm Φ (fluxForm f) y)) x = 0 := by
  let η := pullbackTwoForm Φ (fluxForm f)
  let F : Space → Space := fun y => vectorOfTwoFormCLM (η y)
  have hF_flux : fluxForm F = η := by
    funext y
    exact curryLeft_vectorOfTwoForm (η y)
  have hF_diff : DifferentiableAt ℝ F x :=
    (contDiff_vectorOfPullback hf hΦ).differentiable (by simp) x
  rw [← extDeriv_fluxForm_apply_direction hF_diff, hF_flux]
  have hpull : extDeriv η x =
      (extDeriv (fluxForm f) (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) := by
    refine extDeriv_pullback (r := ∞) ?_ hΦ.contDiffAt (by simp)
    exact (volumeForm.curryLeft.contDiff.comp hf).differentiable (by simp) (Φ x)
  rw [hpull]
  have hclosed : extDeriv (fluxForm f) (Φ x) = 0 :=
    (extDeriv_fluxForm_eq_zero_iff (hf.differentiable (by simp) (Φ x))).2 (hdiv (Φ x))
  simp [hclosed]

/-- Cofactor/minor bound: pulling back `fluxForm f y` by `L` scales the dual vector norm by
at most `2 * ‖L‖ ^ 2`. In particular, for `‖L‖ ≤ 3 / 2`, the norm is at most `(9 / 2) * ‖f y‖`. -/
lemma norm_vectorOfPullback_le (v : Space) (L : Space →L[ℝ] Space) :
    ‖vectorOfTwoFormCLM ((volumeForm.curryLeft v).compContinuousLinearMap L)‖ ≤
      2 * ‖L‖ ^ 2 * ‖v‖ := by
  have hcoord : ∀ i : Fin 3,
      (vectorOfTwoFormCLM ((volumeForm.curryLeft v).compContinuousLinearMap L) i) ^ 2 ≤
        (‖L‖ ^ 2 * ‖v‖) ^ 2 := by
    intro i
    have hval : vectorOfTwoFormCLM ((volumeForm.curryLeft v).compContinuousLinearMap L) i =
        inner ℝ v (crossProduct (L (dualBasisPair i 0)) (L (dualBasisPair i 1))) := by
      change volumeForm (Matrix.vecCons v (⇑L ∘ dualBasisPair i)) = _
      rw [volumeForm_apply]
      rfl
    have habs : |vectorOfTwoFormCLM ((volumeForm.curryLeft v).compContinuousLinearMap L) i| ≤
        ‖L‖ ^ 2 * ‖v‖ := by
      rw [hval]
      calc |inner ℝ v (crossProduct (L (dualBasisPair i 0)) (L (dualBasisPair i 1)))|
          ≤ ‖v‖ * ‖crossProduct (L (dualBasisPair i 0)) (L (dualBasisPair i 1))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖L (dualBasisPair i 0)‖ * ‖L (dualBasisPair i 1)‖) :=
            mul_le_mul_of_nonneg_left (norm_crossProduct_le _ _) (norm_nonneg _)
        _ ≤ ‖v‖ * ((‖L‖ * ‖dualBasisPair i 0‖) * (‖L‖ * ‖dualBasisPair i 1‖)) := by
            gcongr
            · exact L.le_opNorm _
            · exact L.le_opNorm _
        _ = ‖L‖ ^ 2 * ‖v‖ := by
            have h0 : ‖dualBasisPair i 0‖ = 1 := by
              fin_cases i <;> simp [dualBasisPair, norm_direction]
            have h1 : ‖dualBasisPair i 1‖ = 1 := by
              fin_cases i <;> simp [dualBasisPair, norm_direction]
            rw [h0, h1]
            ring
    exact sq_le_sq.2 (by rwa [abs_of_nonneg (by positivity : 0 ≤ ‖L‖ ^ 2 * ‖v‖)])
  have hsq : ‖vectorOfTwoFormCLM ((volumeForm.curryLeft v).compContinuousLinearMap L)‖ ^ 2 ≤
      (2 * ‖L‖ ^ 2 * ‖v‖) ^ 2 := by
    rw [space_norm_sq]
    have c0 := hcoord 0
    have c1 := hcoord 1
    have c2 := hcoord 2
    nlinarith [sq_nonneg (‖L‖ ^ 2 * ‖v‖)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-! ## Distributional divergence-free fields and smooth mollification of Lipschitz functions -/

/-- A vector field `v : Space → Space` is divergence-free in distributions if its `L²` inner product
with `grad φ` integrates to zero against every smooth compactly supported scalar test function. -/
def DistSolenoidal (v : Space → Space) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, inner ℝ (v x) (grad φ x) = 0

/-- The integral of a directional derivative of a `C¹` compactly supported scalar function is `0`. -/
lemma integral_fderiv_eq_zero_of_hasCompactSupport {h : Space → ℝ}
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (w : Space) :
    ∫ x, fderiv ℝ h x w = 0 := by
  have hdf_cont : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hdf_supp : HasCompactSupport (fderiv ℝ h) := hsupp.fderiv ℝ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ tsupport (fderiv ℝ h), ‖fderiv ℝ h x‖ ≤ M :=
    hdf_supp.isCompact.exists_bound_of_continuousOn hdf_cont.continuousOn
  let C : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hbound : ∀ x : Space, ‖fderiv ℝ h x‖₊ ≤ C := by
    intro x
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    by_cases hx : x ∈ tsupport (fderiv ℝ h)
    · exact (hM x hx).trans (le_max_left M 0)
    · have hz : fderiv ℝ h x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hz, norm_zero]
      exact le_max_right M 0
  have hdiff : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hLip : LipschitzWith C h := lipschitzWith_of_nnNorm_fderiv_le hdiff hbound
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume)
    (LipschitzWith.const (1 : ℝ)) hLip hsupp (-w)
  have hLHS : (∫ x, lineDeriv ℝ (fun _ : Space => (1 : ℝ)) x (-w) * h x) = 0 := by
    have h0 : ∀ x : Space, lineDeriv ℝ (fun _ : Space => (1 : ℝ)) x (-w) = 0 := by
      intro x
      rw [(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
      simp
    simp [h0]
  have hRHS : (∫ x, lineDeriv ℝ h x (- -w) * (1 : ℝ)) = ∫ x, fderiv ℝ h x w := by
    congr 1 with x
    rw [neg_neg, mul_one, (hdiff x).lineDeriv_eq_fderiv]
  rw [hLHS, hRHS] at hibp
  exact hibp.symm

/-- Every `C¹` vector field with `divV v = 0` is divergence-free in distributions. -/
theorem distSolenoidal_of_divV_eq_zero {v : Space → Space}
    (hv : ContDiff ℝ 1 v) (hdiv : ∀ x, divV v x = 0) :
    DistSolenoidal v := by
  intro φ hφ hsupp
  let h : Fin 3 → Space → ℝ := fun i x => v x i * φ x
  have hh_smooth : ∀ i : Fin 3, ContDiff ℝ 1 (h i) := fun i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp hv).mul (hφ.of_le (by simp))
  have hh_supp : ∀ i : Fin 3, HasCompactSupport (h i) := fun i => hsupp.mul_left
  have hprod : ∀ (i : Fin 3) (x : Space),
      fderiv ℝ (h i) x (direction i) = dx v i x i * φ x + v x i * dx φ i x := by
    intro i x
    let proj : Space →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hvi : HasFDerivAt (fun y : Space => v y i) (proj.comp (fderiv ℝ v x)) x :=
      proj.hasFDerivAt.comp x (hv.differentiable one_ne_zero x).hasFDerivAt
    have hφx : HasFDerivAt φ (fderiv ℝ φ x) x :=
      (hφ.differentiable (by simp) x).hasFDerivAt
    have hmul : HasFDerivAt (h i)
        (v x i • fderiv ℝ φ x + φ x • proj.comp (fderiv ℝ v x)) x := hvi.mul hφx
    rw [hmul.fderiv]
    change v x i * fderiv ℝ φ x (direction i) + φ x * (fderiv ℝ v x (direction i)) i =
      dx v i x i * φ x + v x i * dx φ i x
    unfold dx
    ring
  have hpt : ∀ x : Space,
      inner ℝ (v x) (grad φ x) = ∑ i : Fin 3, fderiv ℝ (h i) x (direction i) := by
    intro x
    simp_rw [hprod]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hdivx : (∑ i : Fin 3, dx v i x i) = divV v x := rfl
    rw [hdivx, hdiv x, zero_mul, zero_add, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, grad]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_comm _ _
  simp_rw [hpt]
  have hint : ∀ i : Fin 3,
      Integrable (fun x => fderiv ℝ (h i) x (direction i)) volume := by
    intro i
    have hcont : Continuous (fun x => fderiv ℝ (h i) x (direction i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (direction i)).continuous.comp
        ((hh_smooth i).continuous_fderiv one_ne_zero)
    have hcs : HasCompactSupport (fun x => fderiv ℝ (h i) x (direction i)) :=
      (hh_supp i).fderiv_apply (𝕜 := ℝ) (direction i)
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint01 : Integrable
      (fun x => fderiv ℝ (h 0) x (direction 0) + fderiv ℝ (h 1) x (direction 1)) volume :=
    (hint 0).add (hint 1)
  simp_rw [Fin.sum_univ_three]
  rw [integral_add hint01 (hint 2), integral_add (hint 0) (hint 1)]
  rw [integral_fderiv_eq_zero_of_hasCompactSupport (hh_smooth 0) (hh_supp 0) (direction 0),
    integral_fderiv_eq_zero_of_hasCompactSupport (hh_smooth 1) (hh_supp 1) (direction 1),
    integral_fderiv_eq_zero_of_hasCompactSupport (hh_smooth 2) (hh_supp 2) (direction 2)]
  ring

/-- Standard shrinking sequence of `C^∞` bump functions on `Space` with outer radius `1 / (n + 1)`
and inner radius `1 / (2 * (n + 1))`. -/
def mollifierBump (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hn]
    linarith

/-- Smooth convolution approximation `ρ_n = ψ_n ⋆ ρ` of a scalar function `ρ : Space → ℝ`. -/
def smoothApprox (ρ : Space → ℝ) (n : ℕ) : Space → ℝ :=
  (mollifierBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ

lemma contDiff_smoothApprox {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothApprox ρ n) :=
  (mollifierBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (mollifierBump n).contDiff_normed hρ.continuous.locallyIntegrable

lemma abs_smoothApprox_sub_le {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ) (n : ℕ) (x : Space) :
    |smoothApprox ρ n x - ρ x| ≤ 1 / ((n : ℝ) + 1) := by
  rw [← Real.dist_eq]
  refine (mollifierBump n).dist_normed_convolution_le hρ.continuous.aestronglyMeasurable ?_
  intro y hy
  have h1 : dist (ρ y) (ρ x) ≤ 1 * dist y x := by simpa using hρ.dist_le_mul y x
  have h2 : dist y x < 1 / ((n : ℝ) + 1) := by
    simpa [mollifierBump] using mem_ball.1 hy
  linarith

lemma abs_smoothApprox_le {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ) (n : ℕ) (x : Space) :
    |smoothApprox ρ n x| ≤ |ρ x| + 1 := by
  have hsub := abs_smoothApprox_sub_le hρ n x
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have htri : |smoothApprox ρ n x| ≤ |smoothApprox ρ n x - ρ x| + |ρ x| := by
    simpa [sub_add_cancel] using abs_add_le (smoothApprox ρ n x - ρ x) (ρ x)
  linarith

lemma tendsto_smoothApprox {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ) (x : Space) :
    Tendsto (fun n => smoothApprox ρ n x) atTop (𝓝 (ρ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [Real.norm_eq_abs] using abs_smoothApprox_sub_le hρ n x

lemma lipschitzWith_smoothApprox {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ) (n : ℕ) :
    LipschitzWith 1 (smoothApprox ρ n) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x₁ x₂
  let ψ : Space → ℝ := (mollifierBump n).normed volume
  have hψ_cont : Continuous ψ := ((mollifierBump n).contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hψ_supp : HasCompactSupport ψ := (mollifierBump n).hasCompactSupport_normed
  have hψ_nn : ∀ y, 0 ≤ ψ y := (mollifierBump n).nonneg_normed
  have hψ_int1 : ∫ y, ψ y = 1 := (mollifierBump n).integral_normed
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_supp
  have hint : ∀ x : Space, Integrable (fun y => ψ y * ρ (x - y)) volume := by
    intro x
    refine (hψ_cont.mul (hρ.continuous.comp (continuous_const.sub continuous_id'))).integrable_of_hasCompactSupport ?_
    exact hψ_supp.mul_right
  have hsub : smoothApprox ρ n x₁ - smoothApprox ρ n x₂ =
      ∫ y, ψ y * (ρ (x₁ - y) - ρ (x₂ - y)) := by
    change (∫ y, ψ y * ρ (x₁ - y)) - (∫ y, ψ y * ρ (x₂ - y)) = _
    rw [← integral_sub (hint x₁) (hint x₂)]
    congr 1 with y
    ring
  rw [hsub, NNReal.coe_one, one_mul]
  calc ‖∫ y, ψ y * (ρ (x₁ - y) - ρ (x₂ - y))‖
      ≤ ∫ y, ψ y * ‖x₁ - x₂‖ := by
          refine norm_integral_le_of_norm_le (hψ_int.mul_const ‖x₁ - x₂‖)
            (Eventually.of_forall fun y => ?_)
          rw [norm_mul, Real.norm_of_nonneg (hψ_nn y)]
          refine mul_le_mul_of_nonneg_left ?_ (hψ_nn y)
          have hL : dist (ρ (x₁ - y)) (ρ (x₂ - y)) ≤ 1 * dist (x₁ - y) (x₂ - y) := by
            simpa using hρ.dist_le_mul (x₁ - y) (x₂ - y)
          simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hL
    _ = (∫ y, ψ y) * ‖x₁ - x₂‖ := integral_mul_const _ _
    _ = ‖x₁ - x₂‖ := by rw [hψ_int1, one_mul]

lemma norm_fderiv_smoothApprox_le {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ) (n : ℕ) (x : Space) :
    ‖fderiv ℝ (smoothApprox ρ n) x‖ ≤ 1 := by
  simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_smoothApprox hρ n) (x₀ := x)

/-- The derivative of `smoothApprox ρ n` equals the convolution of `ψ_n` with `fderiv ℝ ρ`. -/
lemma fderiv_smoothApprox_eq_convolution {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ)
    (n : ℕ) (x : Space) :
    fderiv ℝ (smoothApprox ρ n) x =
      ((mollifierBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fderiv ℝ ρ)) x := by
  let ψ : Space → ℝ := (mollifierBump n).normed volume
  have hψ_cont : Continuous ψ := ((mollifierBump n).contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hψ_supp : HasCompactSupport ψ := (mollifierBump n).hasCompactSupport_normed
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_supp
  have hconv_int : Integrable (fun y => ψ y • fderiv ℝ ρ (x - y)) volume := by
    have hmeas : Measurable (fun y => ψ y • fderiv ℝ ρ (x - y)) :=
      hψ_cont.measurable.smul ((measurable_fderiv ℝ ρ).comp (measurable_const.sub measurable_id))
    refine hψ_int.norm.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    have hfd : ‖fderiv ℝ ρ (x - y)‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ hρ (x₀ := x - y)
    nlinarith [norm_nonneg (ψ y)]
  ext v
  let ev : (Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hRHS : (((mollifierBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fderiv ℝ ρ)) x) v = ∫ y, ψ y * (fderiv ℝ ρ (x - y) v) := by
    change ev (∫ y, ψ y • fderiv ℝ ρ (x - y)) = _
    rw [← ev.integral_comp_comm hconv_int]
    rfl
  rw [hRHS]
  -- Left-hand side as `t → 0⁺` limit of difference quotients
  have hsmooth : DifferentiableAt ℝ (smoothApprox ρ n) x :=
    (contDiff_smoothApprox hρ n).differentiable (by simp) x
  have hderiv0 : HasDerivAt (fun t : ℝ => smoothApprox ρ n (x + t • v))
      (fderiv ℝ (smoothApprox ρ n) x v) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
    have hbase : HasFDerivAt (smoothApprox ρ n) (fderiv ℝ (smoothApprox ρ n) x)
        (x + (0 : ℝ) • v) := by
      simpa using hsmooth.hasFDerivAt
    exact hbase.comp_hasDerivAt 0 hlin
  have hLHS_lim : Tendsto
      (fun t : ℝ => t⁻¹ • (smoothApprox ρ n (x + t • v) - smoothApprox ρ n x))
      (𝓝[>] 0) (𝓝 (fderiv ℝ (smoothApprox ρ n) x v)) := by
    simpa using hderiv0.tendsto_slope_zero_right
  -- Express difference quotients as integrals
  have hint_shift : ∀ z : Space, Integrable (fun y => ψ y * ρ (z - y)) volume := by
    intro z
    refine (hψ_cont.mul (hρ.continuous.comp (continuous_const.sub continuous_id'))).integrable_of_hasCompactSupport ?_
    exact hψ_supp.mul_right
  have hquot : ∀ t : ℝ,
      t⁻¹ • (smoothApprox ρ n (x + t • v) - smoothApprox ρ n x) =
        ∫ y, ψ y * (t⁻¹ * (ρ (x - y + t • v) - ρ (x - y))) := by
    intro t
    change t⁻¹ * ((∫ y, ψ y * ρ (x + t • v - y)) - (∫ y, ψ y * ρ (x - y))) = _
    rw [← integral_sub (hint_shift (x + t • v)) (hint_shift x), ← integral_const_mul]
    congr 1 with y
    have hshift : x + t • v - y = x - y + t • v := by abel
    rw [hshift]
    ring
  -- Dominated convergence as `t → 0⁺`
  have hae_diff : ∀ᵐ y ∂volume, DifferentiableAt ℝ ρ (x - y) := by
    have hmp : MeasurePreserving (fun y : Space => x - y) volume volume := by
      have hfn : (fun y : Space => x - y) = (fun y => x + y) ∘ Neg.neg := by
        funext y; exact sub_eq_add_neg x y
      rw [hfn]
      exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
    exact hmp.quasiMeasurePreserving.ae hρ.ae_differentiableAt
  have hRHS_lim : Tendsto
      (fun t : ℝ => ∫ y, ψ y * (t⁻¹ * (ρ (x - y + t • v) - ρ (x - y))))
      (𝓝[>] 0) (𝓝 (∫ y, ψ y * (fderiv ℝ ρ (x - y) v))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖ψ y‖ * ‖v‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t =>
        (hψ_cont.mul (continuous_const.mul
          ((hρ.continuous.comp ((continuous_const.sub continuous_id').add continuous_const)).sub
            (hρ.continuous.comp (continuous_const.sub continuous_id'))))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
      have hL : ‖ρ (x - y + t • v) - ρ (x - y)‖ ≤ 1 * ‖(x - y + t • v) - (x - y)‖ := by
        simpa [dist_eq_norm] using hρ.dist_le_mul (x - y + t • v) (x - y)
      have htv : ‖(x - y + t • v) - (x - y)‖ = t * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      rw [one_mul, htv] at hL
      calc ‖ψ y‖ * (t⁻¹ * ‖ρ (x - y + t • v) - ρ (x - y)‖)
          ≤ ‖ψ y‖ * (t⁻¹ * (t * ‖v‖)) := by gcongr
        _ = ‖ψ y‖ * ‖v‖ := by rw [inv_mul_cancel_left₀ ht.ne']
    · exact hψ_int.norm.mul_const ‖v‖
    · filter_upwards [hae_diff] with y hy
      have hd : HasDerivAt (fun t : ℝ => ρ (x - y + t • v)) (fderiv ℝ ρ (x - y) v) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => x - y + t • v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add (x - y)
        have hbase : HasFDerivAt ρ (fderiv ℝ ρ (x - y)) (x - y + (0 : ℝ) • v) := by
          simpa using hy.hasFDerivAt
        exact hbase.comp_hasDerivAt 0 hlin
      have hslope : Tendsto (fun t : ℝ => t⁻¹ * (ρ (x - y + t • v) - ρ (x - y)))
          (𝓝[>] 0) (𝓝 (fderiv ℝ ρ (x - y) v)) := by
        simpa [smul_eq_mul] using hd.tendsto_slope_zero_right
      exact tendsto_const_nhds.mul hslope
  simp_rw [hquot] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-- For a `1`-Lipschitz function `ρ`, `fderiv ℝ (smoothApprox ρ n)` converges to `fderiv ℝ ρ`
almost everywhere as `n → ∞`. -/
lemma ae_tendsto_fderiv_smoothApprox {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ) :
    ∀ᵐ x ∂volume, Tendsto (fun n => fderiv ℝ (smoothApprox ρ n) x) atTop (𝓝 (fderiv ℝ ρ x)) := by
  have hloc : LocallyIntegrable (fderiv ℝ ρ) volume := by
    have hmem : MemLp (fderiv ℝ ρ) ∞ volume :=
      memLp_top_of_bound (measurable_fderiv ℝ ρ).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by simpa using norm_fderiv_le_of_lipschitz ℝ hρ (x₀ := x))
    exact hmem.locallyIntegrable le_top
  have hrOut : Tendsto (fun n : ℕ => (mollifierBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n : ℕ in atTop, (mollifierBump n).rOut ≤ 2 * (mollifierBump n).rIn := by
    refine Eventually.of_forall fun n => ?_
    simp only [mollifierBump]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    norm_num
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    hrOut hratio hloc] with x hx
  simpa [← fderiv_smoothApprox_eq_convolution hρ _ x] using hx

/-! ## Deformation `Φ_z(x) = x + ρ(x) z` and pullback-averaged solenoidal truncation -/

/-- Parameter ball `B_{1/2}(0) ⊂ Space` over which pullbacks are averaged. -/
abbrev paramBall : Set Space := ball (0 : Space) (1 / 2)

lemma measure_paramBall_pos : 0 < volume paramBall :=
  measure_ball_pos volume 0 (by norm_num)

lemma measure_paramBall_ne_top : volume paramBall ≠ ⊤ :=
  measure_ball_lt_top.ne

lemma volume_real_paramBall_pos : 0 < volume.real paramBall :=
  ENNReal.toReal_pos measure_paramBall_pos.ne' measure_paramBall_ne_top

/-- Deformation `Φ_z(x) = x + ρ(x) z` associated with a scalar distance function `ρ`. -/
def deformMap (ρ : Space → ℝ) (z : Space) (x : Space) : Space :=
  x + ρ x • z

/-- Vector field dual to the pulled-back flux `2`-form `(Φ_z)* (fluxForm f)`. -/
def pullbackVector (f : Space → Space) (ρ : Space → ℝ) (z : Space) (x : Space) : Space :=
  vectorOfTwoFormCLM (pullbackTwoForm (deformMap ρ z) (fluxForm f) x)

/-- Averaged pullback flux `2`-form over `z ∈ B_{1/2}(0)` with normalized Lebesgue measure. -/
def avgPullbackFlux (f : Space → Space) (ρ : Space → ℝ) (x : Space) : TwoForm :=
  ⨍ z in paramBall, pullbackTwoForm (deformMap ρ z) (fluxForm f) x

/-- Solenoidal bounded truncation `f_low` obtained by averaging the pullbacks of the flux
two-form of `f` under `Φ_z(x) = x + dist(x, G) z` over `z ∈ B_{1/2}(0)`. -/
def solenoidalTrunc (f : Space → Space) (a : ℝ) (x : Space) : Space :=
  vectorOfTwoFormCLM (avgPullbackFlux f (goodDist f a) x)

lemma lipschitzWith_goodDist (f : Space → Space) (a : ℝ) :
    LipschitzWith 1 (goodDist f a) :=
  lipschitz_infDist_pt (goodSet f a)

lemma lipschitzWith_deformMap {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ)
    {z : Space} (hz : z ∈ paramBall) :
    LipschitzWith (3 / 2 : ℝ≥0) (deformMap ρ z) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x₁ x₂
  have hz_lt : ‖z‖ < 1 / 2 := by simpa [paramBall, dist_zero_right] using hz
  have hsub : deformMap ρ z x₁ - deformMap ρ z x₂ = (x₁ - x₂) + (ρ x₁ - ρ x₂) • z := by
    simp [deformMap, sub_smul]
    abel
  rw [hsub]
  have hL : |ρ x₁ - ρ x₂| ≤ ‖x₁ - x₂‖ := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using hρ.dist_le_mul x₁ x₂
  calc ‖(x₁ - x₂) + (ρ x₁ - ρ x₂) • z‖
      ≤ ‖x₁ - x₂‖ + ‖(ρ x₁ - ρ x₂) • z‖ := norm_add_le _ _
    _ = ‖x₁ - x₂‖ + |ρ x₁ - ρ x₂| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x₁ - x₂‖ + ‖x₁ - x₂‖ * (1 / 2) := by gcongr
    _ = ((3 / 2 : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by
        push_cast
        ring

lemma norm_fderiv_deformMap_le {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ)
    {z : Space} (hz : z ∈ paramBall) (x : Space) :
    ‖fderiv ℝ (deformMap ρ z) x‖ ≤ 3 / 2 := by
  have h := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_deformMap hρ hz) (x₀ := x)
  push_cast at h
  exact h

lemma norm_pullbackVector_le {f : Space → Space} {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ)
    {z : Space} (hz : z ∈ paramBall) (x : Space) :
    ‖pullbackVector f ρ z x‖ ≤ (9 / 2) * ‖f (deformMap ρ z x)‖ := by
  unfold pullbackVector pullbackTwoForm fluxForm
  calc ‖vectorOfTwoFormCLM
        ((volumeForm.curryLeft (f (deformMap ρ z x))).compContinuousLinearMap
          (fderiv ℝ (deformMap ρ z) x))‖
      ≤ 2 * ‖fderiv ℝ (deformMap ρ z) x‖ ^ 2 * ‖f (deformMap ρ z x)‖ :=
        norm_vectorOfPullback_le _ _
    _ ≤ 2 * (3 / 2 : ℝ) ^ 2 * ‖f (deformMap ρ z x)‖ := by
        gcongr
        exact norm_fderiv_deformMap_le hρ hz x
    _ = (9 / 2) * ‖f (deformMap ρ z x)‖ := by ring

lemma pullbackVector_coord_apply (f : Space → Space) (ρ : Space → ℝ) (z x : Space) (i : Fin 3) :
    pullbackVector f ρ z x i =
      inner ℝ (f (deformMap ρ z x))
        (crossProduct (fderiv ℝ (deformMap ρ z) x (dualBasisPair i 0))
          (fderiv ℝ (deformMap ρ z) x (dualBasisPair i 1))) := by
  change volumeForm (Matrix.vecCons (f (deformMap ρ z x))
    (⇑(fderiv ℝ (deformMap ρ z) x) ∘ dualBasisPair i)) = _
  rw [volumeForm_apply]
  rfl

attribute [irreducible] vectorOfTwoFormCLM

lemma measurable_pullbackVector_uncurry {f : Space → Space} (hf : Continuous f)
    {ρ : Space → ℝ} (hρ : Continuous ρ) :
    Measurable (fun p : Space × Space => pullbackVector f ρ p.1 p.2) := by
  have hdef_cont : Continuous (Function.uncurry (deformMap ρ)) :=
    continuous_snd.add ((hρ.comp continuous_snd).smul continuous_fst)
  have hf_comp : Measurable (fun p : Space × Space => f (deformMap ρ p.1 p.2)) :=
    (hf.comp hdef_cont).measurable
  have hcross : ∀ u w : Space × Space → Space,
      Measurable u → Measurable w → Measurable (fun p => crossProduct (u p) (w p)) := by
    intro u w hu hw
    have hcu : ∀ j : Fin 3, Measurable (fun p => u p j) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hu
    have hcw : ∀ j : Fin 3, Measurable (fun p => w p j) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hw
    have hpi : Measurable (fun p : Space × Space =>
        ![u p 1 * w p 2 - u p 2 * w p 1,
          u p 2 * w p 0 - u p 0 * w p 2,
          u p 0 * w p 1 - u p 1 * w p 0]) := by
      rw [measurable_pi_iff]
      intro j
      fin_cases j
      · dsimp only [Matrix.cons_val_zero]
        exact ((hcu 1).mul (hcw 2)).sub ((hcu 2).mul (hcw 1))
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ((hcu 2).mul (hcw 0)).sub ((hcu 0).mul (hcw 2))
      · change Measurable (fun p => u p 0 * w p 1 - u p 1 * w p 0)
        exact ((hcu 0).mul (hcw 1)).sub ((hcu 1).mul (hcw 0))
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp hpi
  have hpi : Measurable (fun p : Space × Space => fun i : Fin 3 =>
      pullbackVector f ρ p.1 p.2 i) := by
    rw [measurable_pi_iff]
    intro i
    simp_rw [pullbackVector_coord_apply]
    have hL0 : Measurable (fun p : Space × Space =>
        fderiv ℝ (deformMap ρ p.1) p.2 (dualBasisPair i 0)) :=
      measurable_fderiv_apply_const_with_param ℝ hdef_cont (dualBasisPair i 0)
    have hL1 : Measurable (fun p : Space × Space =>
        fderiv ℝ (deformMap ρ p.1) p.2 (dualBasisPair i 1)) :=
      measurable_fderiv_apply_const_with_param ℝ hdef_cont (dualBasisPair i 1)
    exact Continuous.measurable2 continuous_inner hf_comp (hcross _ _ hL0 hL1)
  have hEq : (fun p : Space × Space => pullbackVector f ρ p.1 p.2) =
      fun p => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i => pullbackVector f ρ p.1 p.2 i) := by
    funext p; ext i; rfl
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp hpi

lemma integrableOn_pullbackVector_paramBall {f : Space → Space} (hf : Continuous f)
    {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ) (x : Space) :
    IntegrableOn (fun z => pullbackVector f ρ z x) paramBall volume := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ closedBall x (|ρ x| + 1), ‖f y‖ ≤ M :=
    (isCompact_closedBall x (|ρ x| + 1)).exists_bound_of_continuousOn hf.continuousOn
  have hpair : Measurable (fun z : Space => (z, x)) :=
    measurable_id.prodMk measurable_const
  have hmeas : Measurable (fun z => pullbackVector f ρ z x) :=
    Measurable.comp (g := fun p : Space × Space => pullbackVector f ρ p.1 p.2)
      (f := fun z : Space => (z, x))
      (measurable_pullbackVector_uncurry hf hρ.continuous) hpair
  have hconst : IntegrableOn (fun _ : Space => (9 / 2) * max M 0) paramBall volume :=
    integrableOn_const (hs := measure_paramBall_ne_top) (hC := eNorm_ne_top)
  refine hconst.mono' hmeas.aestronglyMeasurable ?_
  have hae_ball : ∀ᵐ z ∂(volume.restrict paramBall), z ∈ paramBall :=
    ae_restrict_mem (s := paramBall) measurableSet_ball
  filter_upwards [hae_ball] with z hz
  have hmem : deformMap ρ z x ∈ closedBall x (|ρ x| + 1) := by
    rw [mem_closedBall, dist_eq_norm]
    have hz_lt : ‖z‖ < 1 / 2 := by simpa [paramBall, dist_zero_right] using hz
    calc ‖(x + ρ x • z) - x‖ = |ρ x| * ‖z‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ |ρ x| * (1 / 2) := mul_le_mul_of_nonneg_left hz_lt.le (abs_nonneg _)
      _ ≤ |ρ x| + 1 := by nlinarith [abs_nonneg (ρ x)]
  calc ‖pullbackVector f ρ z x‖
      ≤ (9 / 2) * ‖f (deformMap ρ z x)‖ := norm_pullbackVector_le hρ hz x
    _ ≤ (9 / 2) * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM _ hmem).trans (le_max_left _ _)) (by norm_num)

lemma avgPullback_vector_eq {f : Space → Space} (hf : Continuous f)
    {ρ : Space → ℝ} (hρ : LipschitzWith 1 ρ) (x : Space) :
    vectorOfTwoFormCLM (avgPullbackFlux f ρ x) = ⨍ z in paramBall, pullbackVector f ρ z x := by
  unfold avgPullbackFlux
  rw [setAverage_eq, setAverage_eq, map_smul]
  congr 1
  have hEq : (fun z => pullbackTwoForm (deformMap ρ z) (fluxForm f) x) =
      fun z => volumeForm.curryLeft (pullbackVector f ρ z x) := by
    funext z
    exact (curryLeft_vectorOfTwoForm _).symm
  rw [hEq]
  have hint_vec : Integrable (fun z => pullbackVector f ρ z x) (volume.restrict paramBall) :=
    integrableOn_pullbackVector_paramBall hf hρ x
  have hint_form : Integrable (fun z => volumeForm.curryLeft (pullbackVector f ρ z x))
      (volume.restrict paramBall) :=
    volumeForm.curryLeft.integrable_comp hint_vec
  rw [← vectorOfTwoFormCLM.integral_comp_comm hint_form]
  exact integral_congr_ae (Eventually.of_forall fun z => vectorOfTwoForm_curryLeft _)

lemma solenoidalTrunc_eq_setAverage {f : Space → Space} (hf : Continuous f)
    (a : ℝ) (x : Space) :
    solenoidalTrunc f a x = ⨍ z in paramBall, pullbackVector f (goodDist f a) z x :=
  avgPullback_vector_eq hf (lipschitzWith_goodDist f a) x

/-- The truncated flow `solenoidalTrunc f a` is Borel measurable. -/
theorem measurable_solenoidalTrunc {f : Space → Space} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    Measurable (solenoidalTrunc f a) := by
  have hEq : solenoidalTrunc f a =
      fun x => (volume.real paramBall)⁻¹ •
        ∫ z in paramBall, pullbackVector f (goodDist f a) z x := by
    funext x
    rw [solenoidalTrunc_eq_setAverage hf.continuous a x, setAverage_eq]
  rw [hEq]
  have hsm : StronglyMeasurable
      (fun p : Space × Space => pullbackVector f (goodDist f a) p.1 p.2) :=
    (measurable_pullbackVector_uncurry hf.continuous
      (lipschitzWith_goodDist f a).continuous).stronglyMeasurable
  have hint_meas : StronglyMeasurable
      (fun x : Space => ∫ z in paramBall, pullbackVector f (goodDist f a) z x) :=
    hsm.integral_prod_left
  exact (hint_meas.const_smul (volume.real paramBall)⁻¹).measurable

/-- Almost everywhere on `goodSet f a`, `solenoidalTrunc f a` coincides with `f`. -/
theorem solenoidalTrunc_ae_eq_on_goodSet {f : Space → Space} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ∀ᵐ x ∂volume, x ∈ goodSet f a → solenoidalTrunc f a x = f x := by
  let ρ := goodDist f a
  have hρ : LipschitzWith 1 ρ := lipschitzWith_goodDist f a
  filter_upwards [hρ.ae_differentiableAt] with x hdiff hx
  have hρ0 : ρ x = 0 := infDist_zero_of_mem hx
  have hmin : IsLocalMin ρ x := by
    refine Eventually.of_forall fun y => ?_
    rw [hρ0]
    exact infDist_nonneg
  have hfd0 : fderiv ℝ ρ x = 0 := hmin.fderiv_eq_zero
  have hpull : ∀ z : Space, pullbackVector f ρ z x = f x := by
    intro z
    have hdf : HasFDerivAt (deformMap ρ z)
        (ContinuousLinearMap.id ℝ Space + (fderiv ℝ ρ x).smulRight z) x :=
      (hasFDerivAt_id x).add (hdiff.hasFDerivAt.smul_const z)
    have hfd_def : fderiv ℝ (deformMap ρ z) x = ContinuousLinearMap.id ℝ Space := by
      rw [hdf.fderiv, hfd0]
      ext w
      simp
    have hpt_def : deformMap ρ z x = x := by simp [deformMap, hρ0]
    unfold pullbackVector pullbackTwoForm fluxForm
    rw [hpt_def, hfd_def]
    have hid : (volumeForm.curryLeft (f x)).compContinuousLinearMap
        (ContinuousLinearMap.id ℝ Space) = volumeForm.curryLeft (f x) := by
      ext m; rfl
    rw [hid, vectorOfTwoForm_curryLeft]
  rw [solenoidalTrunc_eq_setAverage hf.continuous a x]
  change (⨍ z in paramBall, pullbackVector f ρ z x) = f x
  simp_rw [hpull]
  rw [setAverage_eq, setIntegral_const, smul_smul,
    inv_mul_cancel₀ volume_real_paramBall_pos.ne', one_smul]

lemma integral_paramBall_scale {f : Space → Space} (hf : Continuous f)
    (x : Space) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∫ z in paramBall, ‖f (x + r₀ • z)‖ =
      (r₀⁻¹ ^ 3) * ∫ y in ball x (r₀ / 2), ‖f y‖ := by
  rw [integral_ball_shift x (r₀ / 2)]
  have hpre : (fun z : Space => r₀ • z) ⁻¹' ball (0 : Space) (r₀ / 2) = paramBall := by
    ext z
    simp only [mem_preimage, mem_ball, dist_zero_right, paramBall, norm_smul,
      Real.norm_of_nonneg hr₀.le]
    constructor <;> intro h
    · exact (mul_lt_mul_iff_right₀ hr₀).1 (by linarith)
    · have := (mul_lt_mul_iff_right₀ hr₀).2 h
      linarith
  have hmap := Measure.map_addHaar_smul (μ := volume) (E := Space) hr₀.ne'
  rw [finrank_space, abs_of_pos (inv_pos.2 (pow_pos hr₀ 3)), ← inv_pow] at hmap
  have hsm : ∫ w in ball (0 : Space) (r₀ / 2), ‖f (x + w)‖ ∂(Measure.map (fun z : Space => r₀ • z) volume) =
      ∫ z in paramBall, ‖f (x + r₀ • z)‖ := by
    rw [← hpre]
    exact setIntegral_map measurableSet_ball
      (hf.comp (continuous_const.add continuous_id')).norm.aestronglyMeasurable
      (continuous_const_smul r₀).measurable.aemeasurable
  rw [← hsm, hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma integral_ball_le_of_mem_goodSet {f : Space → Space} (hf : Continuous f)
    {a : ℝ} (ha : 0 ≤ a) {p : Space} (hp : p ∈ goodSet f a) {r : ℝ} (hr : 0 < r) :
    ∫ y in ball p r, ‖f y‖ ≤ (2 * a) * volume.real (ball p r) := by
  have hle : ⨍⁻ y in ball p r, ENNReal.ofReal ‖f y‖ ≤ ENNReal.ofReal (2 * a) :=
    (le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) => ⨍⁻ y in ball p s, ENNReal.ofReal ‖f y‖)
      r hr).trans hp
  rw [setLAverage_ball_of_continuous hf p hr] at hle
  have hb_pos : volume (ball p r) ≠ 0 := (measure_ball_pos volume p hr).ne'
  have hb_top : volume (ball p r) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.inv_mul_le_iff hb_pos hb_top, mul_comm (volume _)] at hle
  have hRHS : ENNReal.ofReal (2 * a) * volume (ball p r) =
      ENNReal.ofReal ((2 * a) * volume.real (ball p r)) := by
    rw [ENNReal.ofReal_mul (p := 2 * a) (by positivity), Measure.real,
      ENNReal.ofReal_toReal hb_top]
  rw [hRHS, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  exact hle

/-- Uniform pointwise `L^∞` bound `‖solenoidalTrunc f a x‖ ≤ 576 * a` everywhere on `Space`. -/
theorem norm_solenoidalTrunc_le {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hf2 : MemLp f 2 volume) {a : ℝ} (ha : 0 < a) (x : Space) :
    ‖solenoidalTrunc f a x‖ ≤ 576 * a := by
  let ρ := goodDist f a
  have hρ : LipschitzWith 1 ρ := lipschitzWith_goodDist f a
  rw [solenoidalTrunc_eq_setAverage hf.continuous a x, setAverage_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 volume_real_paramBall_pos.le)]
  have hcont_z : Continuous (fun z : Space => deformMap ρ z x) :=
    continuous_const.add ((continuous_const (y := ρ x)).smul continuous_id)
  have hcont_norm : Continuous (fun z : Space => (9 / 2) * ‖f (deformMap ρ z x)‖) :=
    ((hf.continuous.comp hcont_z).norm).const_mul (9 / 2)
  have hint_norm : IntegrableOn (fun z => (9 / 2) * ‖f (deformMap ρ z x)‖) paramBall volume :=
    (hcont_norm.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space) (1 / 2))).mono_set ball_subset_closedBall
  have havg_le : ‖∫ z in paramBall, pullbackVector f ρ z x‖ ≤
      (9 / 2) * ∫ z in paramBall, ‖f (x + ρ x • z)‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le hint_norm ?_
    have hae_ball : ∀ᵐ z ∂(volume.restrict paramBall), z ∈ paramBall :=
      ae_restrict_mem (s := paramBall) measurableSet_ball
    filter_upwards [hae_ball] with z hz
    exact norm_pullbackVector_le hρ hz x
  have hv_pos : 0 < volume.real paramBall := volume_real_paramBall_pos
  have hv_ne : volume.real paramBall ≠ 0 := hv_pos.ne'
  have hv_inv_nn : 0 ≤ (volume.real paramBall)⁻¹ := inv_nonneg.2 hv_pos.le
  by_cases hx : x ∈ goodSet f a
  · have hρ0 : ρ x = 0 := infDist_zero_of_mem hx
    have hfx : ‖f x‖ ≤ 2 * a := norm_le_on_goodSet hf.continuous ha.le hx
    have hint_eq : ∫ z in paramBall, ‖f (x + ρ x • z)‖ = volume.real paramBall * ‖f x‖ := by
      simp_rw [hρ0, zero_smul, add_zero]
      rw [setIntegral_const, smul_eq_mul]
    have h1 : (volume.real paramBall)⁻¹ * ‖∫ z in paramBall, pullbackVector f ρ z x‖ ≤
        (volume.real paramBall)⁻¹ * ((9 / 2) * (volume.real paramBall * ‖f x‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ hv_inv_nn
      rw [← hint_eq]
      exact havg_le
    have h2 : (volume.real paramBall)⁻¹ * ((9 / 2) * (volume.real paramBall * ‖f x‖)) =
        (9 / 2) * ‖f x‖ := by
      rw [← mul_assoc, ← mul_assoc, mul_comm ((volume.real paramBall)⁻¹) (9 / 2),
        mul_assoc (9 / 2), inv_mul_cancel₀ hv_ne, mul_one]
    nlinarith
  · have hne : (goodSet f a).Nonempty := goodSet_nonempty hf.continuous hf2 ha
    have hclosed : IsClosed (goodSet f a) := isClosed_goodSet hf.continuous a
    have hr₀ : 0 < ρ x := (hclosed.notMem_iff_infDist_pos hne).1 hx
    have hr₀_ne : ρ x ≠ 0 := hr₀.ne'
    have hr₀_inv_nn : 0 ≤ (ρ x)⁻¹ ^ 3 := by positivity
    obtain ⟨p, hpG, hdist⟩ : ∃ p ∈ goodSet f a, dist x p < (3 / 2) * ρ x :=
      (infDist_lt_iff hne).1 (by change ρ x < (3 / 2) * ρ x; linarith)
    have hsub_ball : ball x (ρ x / 2) ⊆ ball p (2 * ρ x) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      calc dist y p ≤ dist y x + dist x p := dist_triangle y x p
        _ < ρ x / 2 + (3 / 2) * ρ x := add_lt_add hy hdist
        _ = 2 * ρ x := by ring
    have hint_sub : ∫ y in ball x (ρ x / 2), ‖f y‖ ≤ ∫ y in ball p (2 * ρ x), ‖f y‖ := by
      have hint2 : IntegrableOn (fun y => ‖f y‖) (ball p (2 * ρ x)) volume :=
        (hf.continuous.norm.continuousOn.integrableOn_compact
          (isCompact_closedBall p (2 * ρ x))).mono_set ball_subset_closedBall
      exact setIntegral_mono_set hint2 (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall hsub_ball)
    have hp_avg : ∫ y in ball p (2 * ρ x), ‖f y‖ ≤
        (2 * a) * volume.real (ball p (2 * ρ x)) :=
      integral_ball_le_of_mem_goodSet hf.continuous ha.le hpG (by positivity)
    have hvol_2r : volume.real (ball p (2 * ρ x)) =
        64 * (ρ x ^ 3) * volume.real paramBall := by
      have h1 : volume (ball p (2 * ρ x)) =
          ENNReal.ofReal ((2 * ρ x) ^ 3) * volume (ball (0 : Space) 1) := by
        rw [Measure.addHaar_ball volume p (by positivity), finrank_space]
      have h2 : volume paramBall =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ 3) * volume (ball (0 : Space) 1) := by
        rw [Measure.addHaar_ball volume (0 : Space) (by norm_num), finrank_space]
      have hrel : volume (ball p (2 * ρ x)) =
          ENNReal.ofReal (64 * ρ x ^ 3) * volume paramBall := by
        rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (p := 64 * ρ x ^ 3) (by positivity)]
        congr 2
        ring
      simp only [Measure.real, hrel, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 64 * ρ x ^ 3)]
    have hscale_le : ∫ z in paramBall, ‖f (x + ρ x • z)‖ ≤
        128 * a * volume.real paramBall := by
      rw [integral_paramBall_scale hf.continuous x hr₀]
      have hs1 : (ρ x)⁻¹ ^ 3 * ∫ y in ball x (ρ x / 2), ‖f y‖ ≤
          (ρ x)⁻¹ ^ 3 * ((2 * a) * volume.real (ball p (2 * ρ x))) :=
        mul_le_mul_of_nonneg_left (hint_sub.trans hp_avg) hr₀_inv_nn
      have hs2 : (ρ x)⁻¹ ^ 3 * ((2 * a) * volume.real (ball p (2 * ρ x))) =
          128 * a * volume.real paramBall := by
        rw [hvol_2r]
        have hpow_ne : ρ x ^ 3 ≠ 0 := pow_ne_zero 3 hr₀_ne
        rw [inv_pow]
        calc (ρ x ^ 3)⁻¹ * (2 * a * (64 * ρ x ^ 3 * volume.real paramBall))
            = 128 * a * ((ρ x ^ 3)⁻¹ * ρ x ^ 3) * volume.real paramBall := by ring
          _ = 128 * a * volume.real paramBall := by rw [inv_mul_cancel₀ hpow_ne, mul_one]
      linarith
    have hfin1 : (volume.real paramBall)⁻¹ * ‖∫ z in paramBall, pullbackVector f ρ z x‖ ≤
        (volume.real paramBall)⁻¹ * ((9 / 2) * (128 * a * volume.real paramBall)) :=
      mul_le_mul_of_nonneg_left
        (havg_le.trans (mul_le_mul_of_nonneg_left hscale_le (by norm_num))) hv_inv_nn
    have hfin2 : (volume.real paramBall)⁻¹ * ((9 / 2) * (128 * a * volume.real paramBall)) =
        576 * a := by
      calc (volume.real paramBall)⁻¹ * ((9 / 2) * (128 * a * volume.real paramBall))
          = 576 * a * ((volume.real paramBall)⁻¹ * volume.real paramBall) := by ring
        _ = 576 * a := by rw [inv_mul_cancel₀ hv_ne, mul_one]
    linarith

lemma hasCompactSupport_grad {φ : Space → ℝ} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (grad φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  have hfd0 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hmem => hnot ((tsupport_fderiv_subset ℝ) hmem))
  have hg0 : grad φ x = 0 := by
    ext i
    simp [grad, dx, hfd0]
  exact hx hg0

lemma contDiff_grad {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (grad φ) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hpi : ContDiff ℝ ∞ (fun x : Space => fun i : Fin 3 => dx φ i x) := by
    rw [contDiff_pi]
    intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.comp hfd
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

/-- Each fixed-parameter pullback `pullbackVector f (goodDist f a) z` (`z ∈ B_{1/2}(0)`) is
divergence-free in distributions. -/
lemma distSolenoidal_pullbackVector {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hdiv : ∀ x, divV f x = 0) (a : ℝ) {z : Space} (hz : z ∈ paramBall) :
    DistSolenoidal (pullbackVector f (goodDist f a) z) := by
  intro φ hφ hsupp
  let ρ := goodDist f a
  have hρ : LipschitzWith 1 ρ := lipschitzWith_goodDist f a
  let ρ_n : ℕ → Space → ℝ := fun n => smoothApprox ρ n
  have hzero_n : ∀ n : ℕ, ∫ x, inner ℝ (pullbackVector f (ρ_n n) z x) (grad φ x) = 0 := by
    intro n
    have hΦn : ContDiff ℝ ∞ (deformMap (ρ_n n) z) :=
      contDiff_id.add ((contDiff_smoothApprox hρ n).smul contDiff_const)
    have hFn : ContDiff ℝ 1 (pullbackVector f (ρ_n n) z) :=
      (contDiff_vectorOfPullback hf hΦn).of_le (by simp)
    have hdiv_n : ∀ x, divV (pullbackVector f (ρ_n n) z) x = 0 :=
      divV_vectorOfPullback_eq_zero hf hdiv hΦn
    exact distSolenoidal_of_divV_eq_zero hFn hdiv_n φ hφ hsupp
  -- Uniform compactly supported dominating bound
  have hgrad_cont : Continuous (grad φ) := (contDiff_grad hφ).continuous
  have hgrad_supp : HasCompactSupport (grad φ) := hasCompactSupport_grad hsupp
  let K : Set Space := tsupport (grad φ)
  have hK : IsCompact K := hgrad_supp.isCompact
  obtain ⟨M_g, hM_g⟩ : ∃ M_g : ℝ, ∀ x ∈ K, ‖grad φ x‖ ≤ M_g :=
    hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
  obtain ⟨M_ρ, hM_ρ⟩ : ∃ M_ρ : ℝ, ∀ x ∈ K, |ρ x| ≤ M_ρ := by
    simpa only [Real.norm_eq_abs] using
      hK.exists_bound_of_continuousOn hρ.continuous.continuousOn
  obtain ⟨R_K, hR_K⟩ : ∃ R_K : ℝ, ∀ x ∈ K, ‖x‖ ≤ R_K :=
    hK.exists_bound_of_continuousOn continuousOn_id
  let R_big : ℝ := max R_K 0 + (max M_ρ 0 + 1) + 1
  obtain ⟨M_f, hM_f⟩ : ∃ M_f : ℝ, ∀ y ∈ closedBall (0 : Space) R_big, ‖f y‖ ≤ M_f :=
    (isCompact_closedBall 0 R_big).exists_bound_of_continuousOn hf.continuous.continuousOn
  let B_const : ℝ := (9 / 2) * max M_f 0 * max M_g 0
  let bound : Space → ℝ := K.indicator (fun _ => B_const)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff hK.isClosed.measurableSet]
    exact integrableOn_const (hs := hK.measure_lt_top.ne) (hC := eNorm_ne_top)
  have hlim : Tendsto (fun n : ℕ => ∫ x, inner ℝ (pullbackVector f (ρ_n n) z x) (grad φ x))
      atTop (𝓝 (∫ x, inner ℝ (pullbackVector f ρ z x) (grad φ x))) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      have hΦn : ContDiff ℝ ∞ (deformMap (ρ_n n) z) :=
        contDiff_id.add ((contDiff_smoothApprox hρ n).smul contDiff_const)
      exact ((contDiff_vectorOfPullback hf hΦn).continuous.inner hgrad_cont).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · rw [show bound x = B_const from indicator_of_mem hx _]
        have hLip_n : LipschitzWith 1 (ρ_n n) := lipschitzWith_smoothApprox hρ n
        have hz_lt : ‖z‖ < 1 / 2 := by simpa [paramBall, dist_zero_right] using hz
        have hmem_ball : deformMap (ρ_n n) z x ∈ closedBall (0 : Space) R_big := by
          rw [mem_closedBall, dist_zero_right]
          have hρn_le : |ρ_n n x| ≤ max M_ρ 0 + 1 := by
            linarith [abs_smoothApprox_le hρ n x, hM_ρ x hx, le_max_left M_ρ 0]
          have hx_le : ‖x‖ ≤ max R_K 0 := (hR_K x hx).trans (le_max_left _ _)
          calc ‖x + ρ_n n x • z‖ ≤ ‖x‖ + |ρ_n n x| * ‖z‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ max R_K 0 + (max M_ρ 0 + 1) * (1 / 2) := by gcongr
            _ ≤ R_big := by
                dsimp [R_big]
                nlinarith [le_max_right R_K 0, le_max_right M_ρ 0]
        calc ‖inner ℝ (pullbackVector f (ρ_n n) z x) (grad φ x)‖
            ≤ ‖pullbackVector f (ρ_n n) z x‖ * ‖grad φ x‖ := norm_inner_le_norm _ _
          _ ≤ ((9 / 2) * ‖f (deformMap (ρ_n n) z x)‖) * ‖grad φ x‖ := by
              gcongr
              exact norm_pullbackVector_le hLip_n hz x
          _ ≤ ((9 / 2) * max M_f 0) * max M_g 0 := by
              gcongr
              · exact (hM_f _ hmem_ball).trans (le_max_left _ _)
              · exact (hM_g x hx).trans (le_max_left _ _)
          _ = B_const := by ring
      · have hg0 : grad φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [bound, hx, hg0]
    · filter_upwards [hρ.ae_differentiableAt, ae_tendsto_fderiv_smoothApprox hρ] with x hdiff hfd_lim
      have hdf_lim : HasFDerivAt (deformMap ρ z)
          (ContinuousLinearMap.id ℝ Space + (fderiv ℝ ρ x).smulRight z) x :=
        (hasFDerivAt_id x).add (hdiff.hasFDerivAt.smul_const z)
      have hdf_n : ∀ n : ℕ, fderiv ℝ (deformMap (ρ_n n) z) x =
          ContinuousLinearMap.id ℝ Space + (fderiv ℝ (ρ_n n) x).smulRight z := by
        intro n
        have hdn : DifferentiableAt ℝ (ρ_n n) x :=
          (contDiff_smoothApprox hρ n).differentiable (by simp) x
        exact ((hasFDerivAt_id x).add (hdn.hasFDerivAt.smul_const z)).fderiv
      have hdef_tendsto : Tendsto (fun n => deformMap (ρ_n n) z x) atTop (𝓝 (deformMap ρ z x)) :=
        tendsto_const_nhds.add ((tendsto_smoothApprox hρ x).smul tendsto_const_nhds)
      have hf_tendsto : Tendsto (fun n => f (deformMap (ρ_n n) z x)) atTop
          (𝓝 (f (deformMap ρ z x))) :=
        (hf.continuous.tendsto _).comp hdef_tendsto
      have hL_apply : ∀ w : Space,
          Tendsto (fun n => fderiv ℝ (deformMap (ρ_n n) z) x w) atTop
            (𝓝 (fderiv ℝ (deformMap ρ z) x w)) := by
        intro w
        rw [hdf_lim.fderiv]
        simp_rw [hdf_n]
        change Tendsto (fun n => w + (fderiv ℝ (ρ_n n) x w) • z) atTop
          (𝓝 (w + (fderiv ℝ ρ x w) • z))
        have hev : Tendsto (fun n => fderiv ℝ (ρ_n n) x w) atTop (𝓝 (fderiv ℝ ρ x w)) :=
          ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp hfd_lim
        exact tendsto_const_nhds.add (hev.smul tendsto_const_nhds)
      have hcross_tendsto : ∀ u w : ℕ → Space, ∀ u₀ w₀ : Space,
          Tendsto u atTop (𝓝 u₀) → Tendsto w atTop (𝓝 w₀) →
          Tendsto (fun n => crossProduct (u n) (w n)) atTop (𝓝 (crossProduct u₀ w₀)) := by
        intro u w u₀ w₀ hu hw
        have hcu : ∀ j : Fin 3, Tendsto (fun n => u n j) atTop (𝓝 (u₀ j)) := fun j =>
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto _).comp hu
        have hcw : ∀ j : Fin 3, Tendsto (fun n => w n j) atTop (𝓝 (w₀ j)) := fun j =>
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto _).comp hw
        have hpi : Tendsto (fun n : ℕ =>
            ![u n 1 * w n 2 - u n 2 * w n 1,
              u n 2 * w n 0 - u n 0 * w n 2,
              u n 0 * w n 1 - u n 1 * w n 0]) atTop
            (𝓝 ![u₀ 1 * w₀ 2 - u₀ 2 * w₀ 1,
              u₀ 2 * w₀ 0 - u₀ 0 * w₀ 2,
              u₀ 0 * w₀ 1 - u₀ 1 * w₀ 0]) := by
          rw [tendsto_pi_nhds]
          intro j
          fin_cases j
          · dsimp only [Matrix.cons_val_zero]
            exact ((hcu 1).mul (hcw 2)).sub ((hcu 2).mul (hcw 1))
          · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            exact ((hcu 2).mul (hcw 0)).sub ((hcu 0).mul (hcw 2))
          · change Tendsto (fun n => u n 0 * w n 1 - u n 1 * w n 0) atTop
              (𝓝 (u₀ 0 * w₀ 1 - u₀ 1 * w₀ 0))
            exact ((hcu 0).mul (hcw 1)).sub ((hcu 1).mul (hcw 0))
        exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp hpi
      have hvec_tendsto : Tendsto (fun n => pullbackVector f (ρ_n n) z x) atTop
          (𝓝 (pullbackVector f ρ z x)) := by
        have hpi : Tendsto (fun n : ℕ => fun i : Fin 3 => pullbackVector f (ρ_n n) z x i) atTop
            (𝓝 (fun i : Fin 3 => pullbackVector f ρ z x i)) := by
          rw [tendsto_pi_nhds]
          intro i
          simp_rw [pullbackVector_coord_apply]
          exact Tendsto.inner hf_tendsto
            (hcross_tendsto _ _ _ _ (hL_apply (dualBasisPair i 0)) (hL_apply (dualBasisPair i 1)))
        have hEq_n : (fun n => pullbackVector f (ρ_n n) z x) =
            fun n => (EuclideanSpace.equiv (Fin 3) ℝ).symm
              (fun i => pullbackVector f (ρ_n n) z x i) := by
          funext n; ext i; rfl
        rw [hEq_n]
        exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp hpi
      exact Tendsto.inner hvec_tendsto tendsto_const_nhds
  simp_rw [hzero_n] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

/-- The pullback-averaged truncation `solenoidalTrunc f a` is divergence-free in distributions. -/
theorem distSolenoidal_solenoidalTrunc {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hdiv : ∀ x, divV f x = 0) (a : ℝ) :
    DistSolenoidal (solenoidalTrunc f a) := by
  intro φ hφ hsupp
  let ρ := goodDist f a
  have hρ : LipschitzWith 1 ρ := lipschitzWith_goodDist f a
  have hgrad_cont : Continuous (grad φ) := (contDiff_grad hφ).continuous
  have hgrad_supp : HasCompactSupport (grad φ) := hasCompactSupport_grad hsupp
  let K : Set Space := tsupport (grad φ)
  have hK : IsCompact K := hgrad_supp.isCompact
  -- Pull inner product inside the parameter average
  have hinner_avg : ∀ x : Space,
      inner ℝ (solenoidalTrunc f a x) (grad φ x) =
        (volume.real paramBall)⁻¹ *
          ∫ z in paramBall, inner ℝ (pullbackVector f ρ z x) (grad φ x) := by
    intro x
    rw [solenoidalTrunc_eq_setAverage hf.continuous a x, setAverage_eq, real_inner_smul_left]
    congr 1
    let Lx : Space →L[ℝ] ℝ := innerSL ℝ (grad φ x)
    have hL : ∀ v : Space, inner ℝ v (grad φ x) = Lx v := by
      intro v; simp [Lx, real_inner_comm]
    simp_rw [hL]
    exact (Lx.integral_comp_comm (integrableOn_pullbackVector_paramBall hf.continuous hρ x)).symm
  simp_rw [hinner_avg, integral_const_mul]
  -- Fubini on `(volume.restrict paramBall).prod volume`
  obtain ⟨M_g, hM_g⟩ : ∃ M_g : ℝ, ∀ x ∈ K, ‖grad φ x‖ ≤ M_g :=
    hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
  obtain ⟨M_ρ, hM_ρ⟩ : ∃ M_ρ : ℝ, ∀ x ∈ K, |ρ x| ≤ M_ρ := by
    simpa only [Real.norm_eq_abs] using
      hK.exists_bound_of_continuousOn hρ.continuous.continuousOn
  obtain ⟨R_K, hR_K⟩ : ∃ R_K : ℝ, ∀ x ∈ K, ‖x‖ ≤ R_K :=
    hK.exists_bound_of_continuousOn continuousOn_id
  let R_big : ℝ := max R_K 0 + max M_ρ 0 + 1
  obtain ⟨M_f, hM_f⟩ : ∃ M_f : ℝ, ∀ y ∈ closedBall (0 : Space) R_big, ‖f y‖ ≤ M_f :=
    (isCompact_closedBall 0 R_big).exists_bound_of_continuousOn hf.continuous.continuousOn
  let B_const : ℝ := (9 / 2) * max M_f 0 * max M_g 0
  have hprod_int : Integrable
      (Function.uncurry fun z x : Space => inner ℝ (pullbackVector f ρ z x) (grad φ x))
      ((volume.restrict paramBall).prod volume) := by
    have hmeas : Measurable
        (fun p : Space × Space => inner ℝ (pullbackVector f ρ p.1 p.2) (grad φ p.2)) :=
      Continuous.measurable2 continuous_inner
        (measurable_pullbackVector_uncurry hf.continuous hρ.continuous)
        (hgrad_cont.measurable.comp measurable_snd)
    have hdom_x : Integrable (K.indicator fun _ : Space => B_const) volume := by
      rw [integrable_indicator_iff hK.isClosed.measurableSet]
      exact integrableOn_const (hs := hK.measure_lt_top.ne) (hC := eNorm_ne_top)
    have hdom_z : Integrable (fun _ : Space => (1 : ℝ)) (volume.restrict paramBall) :=
      integrableOn_const (hs := measure_paramBall_ne_top) (hC := eNorm_ne_top)
    have hdom_prod : Integrable
        (fun p : Space × Space => (1 : ℝ) * K.indicator (fun _ => B_const) p.2)
        ((volume.restrict paramBall).prod volume) :=
      hdom_z.mul_prod hdom_x
    refine hdom_prod.mono' hmeas.aestronglyMeasurable ?_
    have hae_z : ∀ᵐ p : Space × Space ∂((volume.restrict paramBall).prod volume),
        p.1 ∈ paramBall :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem (s := paramBall) measurableSet_ball)
    filter_upwards [hae_z] with p hpz
    rw [one_mul]
    by_cases hpx : p.2 ∈ K
    · rw [indicator_of_mem hpx]
      have hz_lt : ‖p.1‖ < 1 / 2 := by simpa [paramBall, dist_zero_right] using hpz
      have hmem_ball : deformMap ρ p.1 p.2 ∈ closedBall (0 : Space) R_big := by
        rw [mem_closedBall, dist_zero_right]
        have hx_le : ‖p.2‖ ≤ max R_K 0 := (hR_K p.2 hpx).trans (le_max_left _ _)
        have hρ_le : |ρ p.2| ≤ max M_ρ 0 := (hM_ρ p.2 hpx).trans (le_max_left _ _)
        calc ‖p.2 + ρ p.2 • p.1‖ ≤ ‖p.2‖ + |ρ p.2| * ‖p.1‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ max R_K 0 + max M_ρ 0 * (1 / 2) :=
              add_le_add hx_le (mul_le_mul hρ_le hz_lt.le (norm_nonneg _) (le_max_right _ _))
          _ ≤ R_big := by
              dsimp [R_big]
              nlinarith [le_max_right R_K 0, le_max_right M_ρ 0]
      calc ‖inner ℝ (pullbackVector f ρ p.1 p.2) (grad φ p.2)‖
          ≤ ‖pullbackVector f ρ p.1 p.2‖ * ‖grad φ p.2‖ := norm_inner_le_norm _ _
        _ ≤ ((9 / 2) * ‖f (deformMap ρ p.1 p.2)‖) * ‖grad φ p.2‖ := by
            gcongr
            exact norm_pullbackVector_le hρ hpz p.2
        _ ≤ ((9 / 2) * max M_f 0) * max M_g 0 := by
            gcongr
            · exact (hM_f _ hmem_ball).trans (le_max_left _ _)
            · exact (hM_g p.2 hpx).trans (le_max_left _ _)
        _ = B_const := by ring
    · have hg0 : grad φ p.2 = 0 := image_eq_zero_of_notMem_tsupport hpx
      simp [Function.uncurry, hpx, hg0]
  rw [← integral_integral_swap hprod_int]
  have hzero_z : ∀ᵐ z ∂(volume.restrict paramBall),
      ∫ x, inner ℝ (pullbackVector f ρ z x) (grad φ x) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact distSolenoidal_pullbackVector hf hdiv a hz φ hφ hsupp
  rw [integral_eq_zero_of_ae hzero_z, mul_zero]

/-! ## Universal constant, `L²` integrability, tail-energy estimate, and main theorem -/

/-- Universal constant `C_trunc > 0` bounding both the `L^∞` norm of `solenoidalTrunc f a`
(multiplied by `a`) and the `L²` energy of `f - solenoidalTrunc f a` (multiplied by `H`). -/
def C_trunc : ℝ := 576 + 125 * (2 + 2 * 576 ^ 2)

lemma C_trunc_pos : 0 < C_trunc := by
  unfold C_trunc; norm_num

lemma ae_sq_norm_sub_solenoidalTrunc_le {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hf2 : MemLp f 2 volume) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂volume,
      ‖(f - solenoidalTrunc f a) x‖ ^ 2 ≤
        2 * {y : Space | a < ‖f y‖}.indicator (fun y => ‖f y‖ ^ 2) x +
          ((2 + 2 * 576 ^ 2) * a ^ 2) *
            (goodSet f a)ᶜ.indicator (fun _ => (1 : ℝ)) x := by
  filter_upwards [solenoidalTrunc_ae_eq_on_goodSet hf a] with x hgood
  by_cases hx : x ∈ goodSet f a
  · have heq : solenoidalTrunc f a x = f x := hgood hx
    have h0 : ‖(f - solenoidalTrunc f a) x‖ ^ 2 = 0 := by
      simp [Pi.sub_apply, heq]
    rw [h0]
    have h1 : 0 ≤ {y : Space | a < ‖f y‖}.indicator (fun y => ‖f y‖ ^ 2) x :=
      indicator_nonneg (fun _ _ => sq_nonneg _) x
    have h2 : 0 ≤ (goodSet f a)ᶜ.indicator (fun _ => (1 : ℝ)) x :=
      indicator_nonneg (fun _ _ => zero_le_one) x
    positivity
  · have hxc : x ∈ (goodSet f a)ᶜ := hx
    rw [indicator_of_mem hxc]
    have hlow : ‖solenoidalTrunc f a x‖ ≤ 576 * a := norm_solenoidalTrunc_le hf hf2 ha x
    have htri : ‖(f - solenoidalTrunc f a) x‖ ≤ ‖f x‖ + ‖solenoidalTrunc f a x‖ := by
      rw [Pi.sub_apply]
      exact norm_sub_le (f x) (solenoidalTrunc f a x)
    have hsq1 : ‖(f - solenoidalTrunc f a) x‖ ^ 2 ≤
        2 * ‖f x‖ ^ 2 + 2 * ‖solenoidalTrunc f a x‖ ^ 2 := by
      nlinarith [htri, norm_nonneg ((f - solenoidalTrunc f a) x),
        sq_nonneg (‖f x‖ - ‖solenoidalTrunc f a x‖)]
    have hsq_low : ‖solenoidalTrunc f a x‖ ^ 2 ≤ (576 * a) ^ 2 := by
      nlinarith [hlow, norm_nonneg (solenoidalTrunc f a x)]
    have hfx_split : ‖f x‖ ^ 2 ≤
        a ^ 2 + {y : Space | a < ‖f y‖}.indicator (fun y => ‖f y‖ ^ 2) x := by
      by_cases hfa : a < ‖f x‖
      · rw [indicator_of_mem hfa]
        linarith [sq_nonneg a]
      · have hle : ‖f x‖ ≤ a := not_lt.1 hfa
        have hsqa : ‖f x‖ ^ 2 ≤ a ^ 2 :=
          sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg ha.le])
        have hind0 : 0 ≤ {y : Space | a < ‖f y‖}.indicator (fun y => ‖f y‖ ^ 2) x :=
          indicator_nonneg (fun _ _ => sq_nonneg _) x
        linarith
    nlinarith

lemma integrable_dom_solenoidalTrunc {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hf2 : MemLp f 2 volume) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Space =>
      2 * {y : Space | a < ‖f y‖}.indicator (fun y => ‖f y‖ ^ 2) x +
        ((2 + 2 * 576 ^ 2) * a ^ 2) *
          (goodSet f a)ᶜ.indicator (fun _ => (1 : ℝ)) x) volume := by
  have hs : MeasurableSet {y : Space | a < ‖f y‖} :=
    measurableSet_lt measurable_const hf.continuous.measurable.norm
  have h1 : Integrable (fun x => {y : Space | a < ‖f y‖}.indicator (fun y => ‖f y‖ ^ 2) x)
      volume :=
    hf2.norm.integrable_sq.indicator hs
  have hG : MeasurableSet (goodSet f a)ᶜ :=
    (isClosed_goodSet hf.continuous a).measurableSet.compl
  have hG_fin : volume (goodSet f a)ᶜ ≠ ⊤ :=
    ((measure_compl_goodSet_le hf.continuous hf2 ha).trans_lt ENNReal.ofReal_lt_top).ne
  have h2 : Integrable (fun x => (goodSet f a)ᶜ.indicator (fun _ => (1 : ℝ)) x) volume := by
    rw [integrable_indicator_iff hG]
    exact integrableOn_const (hs := hG_fin) (hC := eNorm_ne_top)
  exact (h1.const_mul 2).add (h2.const_mul ((2 + 2 * 576 ^ 2) * a ^ 2))

/-- The difference `f - solenoidalTrunc f a` lies in `L²`. -/
theorem memLp_sub_solenoidalTrunc {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hf2 : MemLp f 2 volume) {a : ℝ} (ha : 0 < a) :
    MemLp (f - solenoidalTrunc f a) 2 volume := by
  have hmeas : AEStronglyMeasurable (f - solenoidalTrunc f a) volume :=
    hf.continuous.aestronglyMeasurable.sub (measurable_solenoidalTrunc hf a).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (integrable_dom_solenoidalTrunc hf hf2 ha).mono'
    (hmeas.norm.pow 2) ?_
  filter_upwards [ae_sq_norm_sub_solenoidalTrunc_le hf hf2 ha] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hx

/-- The truncated flow `solenoidalTrunc f a` lies in `L²`. -/
theorem memLp_solenoidalTrunc {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hf2 : MemLp f 2 volume) {a : ℝ} (ha : 0 < a) :
    MemLp (solenoidalTrunc f a) 2 volume := by
  have hEq : solenoidalTrunc f a = f - (f - solenoidalTrunc f a) := by
    ext x; simp
  rw [hEq]
  exact hf2.sub (memLp_sub_solenoidalTrunc hf hf2 ha)

/-- Universal `L²` remainder energy bound `energy (f - solenoidalTrunc f a) univ ≤ C_trunc * H`. -/
theorem energy_sub_solenoidalTrunc_le {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hf2 : MemLp f 2 volume) {a : ℝ} (ha : 0 < a) :
    energy (f - solenoidalTrunc f a) univ ≤ C_trunc * tailEnergy f a := by
  unfold energy
  rw [Measure.restrict_univ]
  have hint_diff : Integrable (fun x => ‖(f - solenoidalTrunc f a) x‖ ^ 2) volume :=
    (memLp_sub_solenoidalTrunc hf hf2 ha).norm.integrable_sq
  have hint_dom := integrable_dom_solenoidalTrunc hf hf2 ha
  have hs : MeasurableSet {y : Space | a < ‖f y‖} :=
    measurableSet_lt measurable_const hf.continuous.measurable.norm
  have h1 : Integrable (fun x => {y : Space | a < ‖f y‖}.indicator (fun y => ‖f y‖ ^ 2) x)
      volume :=
    hf2.norm.integrable_sq.indicator hs
  have hG : MeasurableSet (goodSet f a)ᶜ :=
    (isClosed_goodSet hf.continuous a).measurableSet.compl
  have hG_fin : volume (goodSet f a)ᶜ ≠ ⊤ :=
    ((measure_compl_goodSet_le hf.continuous hf2 ha).trans_lt ENNReal.ofReal_lt_top).ne
  have h2 : Integrable (fun x => (goodSet f a)ᶜ.indicator (fun _ => (1 : ℝ)) x) volume := by
    rw [integrable_indicator_iff hG]
    exact integrableOn_const (hs := hG_fin) (hC := eNorm_ne_top)
  have hint_le : (∫ x, ‖(f - solenoidalTrunc f a) x‖ ^ 2) ≤
      ∫ x, (2 * {y : Space | a < ‖f y‖}.indicator (fun y => ‖f y‖ ^ 2) x +
        ((2 + 2 * 576 ^ 2) * a ^ 2) *
          (goodSet f a)ᶜ.indicator (fun _ => (1 : ℝ)) x) :=
    integral_mono_ae hint_diff hint_dom (ae_sq_norm_sub_solenoidalTrunc_le hf hf2 ha)
  have hdom_eval : (∫ x, (2 * {y : Space | a < ‖f y‖}.indicator (fun y => ‖f y‖ ^ 2) x +
        ((2 + 2 * 576 ^ 2) * a ^ 2) *
          (goodSet f a)ᶜ.indicator (fun _ => (1 : ℝ)) x)) =
      2 * tailEnergy f a + ((2 + 2 * 576 ^ 2) * a ^ 2) * volume.real (goodSet f a)ᶜ := by
    rw [integral_add (h1.const_mul 2) (h2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_indicator hs, integral_indicator hG,
      setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hvol_le : volume.real (goodSet f a)ᶜ ≤ 125 * tailEnergy f a / a ^ 2 := by
    have hle := measure_compl_goodSet_le hf.continuous hf2 ha
    have hnn : 0 ≤ 125 * tailEnergy f a / a ^ 2 := by
      have := tailEnergy_nonneg f a
      positivity
    calc volume.real (goodSet f a)ᶜ
        ≤ (ENNReal.ofReal (125 * tailEnergy f a / a ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = 125 * tailEnergy f a / a ^ 2 := ENNReal.toReal_ofReal hnn
  calc (∫ x, ‖(f - solenoidalTrunc f a) x‖ ^ 2)
      ≤ 2 * tailEnergy f a + ((2 + 2 * 576 ^ 2) * a ^ 2) * volume.real (goodSet f a)ᶜ := by
          rwa [hdom_eval] at hint_le
    _ ≤ 2 * tailEnergy f a + ((2 + 2 * 576 ^ 2) * a ^ 2) * (125 * tailEnergy f a / a ^ 2) := by
          gcongr
    _ = (2 + 125 * (2 + 2 * 576 ^ 2)) * tailEnergy f a := by
          have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
          calc 2 * tailEnergy f a + (2 + 2 * 576 ^ 2) * a ^ 2 * (125 * tailEnergy f a / a ^ 2)
              = 2 * tailEnergy f a +
                  125 * (2 + 2 * 576 ^ 2) * tailEnergy f a * (a ^ 2 / a ^ 2) := by ring
            _ = (2 + 125 * (2 + 2 * 576 ^ 2)) * tailEnergy f a := by
                  rw [div_self ha2_ne]; ring
    _ ≤ C_trunc * tailEnergy f a := by
          unfold C_trunc
          have hH := tailEnergy_nonneg f a
          nlinarith

/-- **Solenoidal bounded truncation theorem** (Section 2.1):
There exists an explicit universal constant `C = C_trunc > 0` such that for every smooth vector
field `f : Space → Space` in `L²` with `divV f = 0` and every threshold `a > 0`, the flux
two-form pullback-averaged field `fLow = solenoidalTrunc f a` on the maximal-function good set is:
1. Borel measurable,
2. divergence-free in distributions (`DistSolenoidal fLow`),
3. in `L²` (`MemLp fLow 2 volume`),
4. bounded by `C * a` everywhere (and hence almost everywhere), and
5. within `C * tailEnergy f a` of `f` in `L²` energy (`energy (f - fLow) univ ≤ C * H`). -/
theorem solenoidal_truncation_spec {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hf2 : MemLp f 2 volume) (hdiv : ∀ x, divV f x = 0) {a : ℝ} (ha : 0 < a) :
    let fLow := solenoidalTrunc f a
    Measurable fLow ∧
    DistSolenoidal fLow ∧
    MemLp fLow 2 volume ∧
    (∀ᵐ x ∂volume, ‖fLow x‖ ≤ C_trunc * a) ∧
    energy (f - fLow) univ ≤ C_trunc * tailEnergy f a := by
  refine ⟨measurable_solenoidalTrunc hf a,
    distSolenoidal_solenoidalTrunc hf hdiv a,
    memLp_solenoidalTrunc hf hf2 ha,
    Eventually.of_forall fun x => ?_,
    energy_sub_solenoidalTrunc_le hf hf2 ha⟩
  have hle : ‖solenoidalTrunc f a x‖ ≤ 576 * a := norm_solenoidalTrunc_le hf hf2 ha x
  have hC : (576 : ℝ) ≤ C_trunc := by unfold C_trunc; norm_num
  nlinarith

/-- Existential form of the solenoidal bounded truncation theorem with universal constant `C > 0`. -/
theorem exists_solenoidal_truncation :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Space → Space) (a : ℝ),
        ContDiff ℝ ∞ f → MemLp f 2 volume → (∀ x, divV f x = 0) → 0 < a →
        ∃ fLow : Space → Space,
          fLow = solenoidalTrunc f a ∧
          Measurable fLow ∧
          DistSolenoidal fLow ∧
          MemLp fLow 2 volume ∧
          (∀ᵐ x ∂volume, ‖fLow x‖ ≤ C * a) ∧
          energy (f - fLow) univ ≤ C * tailEnergy f a := by
  refine ⟨C_trunc, C_trunc_pos, fun f a hf hf2 hdiv ha => ⟨solenoidalTrunc f a, rfl, ?_⟩⟩
  exact solenoidal_truncation_spec hf hf2 hdiv ha

end CriticalFlow.Truncation
