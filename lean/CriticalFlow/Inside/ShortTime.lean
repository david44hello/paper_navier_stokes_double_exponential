-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.SmoothData

@[expose] public section
noncomputable section

namespace CriticalFlow.Short

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace
 Pointwise



/-! ## 6. Elementary Young inequalities, initial `L⁶` slice bound, and short-time local energy -/

private lemma on_prod {f : ℝ × Space → ℝ} {I : Set ℝ} {S : Set Space}
    (h : IntegrableOn f (I ×ˢ S) (volume.prod volume)) :
    Integrable f ((volume.restrict I).prod (volume.restrict S)) := by
  rw [Measure.prod_restrict]
  exact h

section ShortTimeEnergy

lemma sq_le_cube_add_one {u : ℝ} (hu : 0 ≤ u) : u ^ 2 ≤ u ^ 3 + 1 := by
  by_cases h1 : u ≤ 1
  · have h2 : u ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
    linarith
  · have h1' : 1 < u := lt_of_not_ge h1
    have h2 : 0 ≤ u ^ 2 * (u - 1) := mul_nonneg (sq_nonneg u) (by linarith)
    nlinarith

lemma sq_le_pow_six_add_one {u : ℝ} (hu : 0 ≤ u) : u ^ 2 ≤ u ^ 6 + 1 := by
  by_cases h1 : u ≤ 1
  · have h2 : u ^ 2 ≤ 1 := by nlinarith
    have h6 : 0 ≤ u ^ 6 := pow_nonneg hu 6
    linarith
  · have h1' : 1 < u := lt_of_not_ge h1
    have h2 : 1 ≤ u ^ 4 := by
      have : 1 ≤ u ^ 2 := by nlinarith
      nlinarith
    have h6 : 0 ≤ u ^ 2 * (u ^ 4 - 1) := mul_nonneg (sq_nonneg u) (by linarith)
    nlinarith

lemma young_three_halves_three {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ x ^ (3 / 2 : ℝ) + y ^ 3 := by
  by_cases hxy : x ≤ y ^ 2
  · have h1 : x * y ≤ y ^ 3 := by nlinarith
    have h2 : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx _
    linarith
  · have hxy' : y ^ 2 < x := lt_of_not_ge hxy
    have hy_le : y ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt hy hx).2 hxy'.le
    have h1 : x * y ≤ x * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hy_le hx
    have hx_pos : 0 < x := lt_of_le_of_lt (sq_nonneg y) hxy'
    have h2 : x * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
      calc x * x ^ (1 / 2 : ℝ)
          = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    have h3 : 0 ≤ y ^ 3 := pow_nonneg hy 3
    linarith

lemma le_of_cube_le_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) :
    a ≤ b := by
  by_contra hlt
  have hlt' : b < a := lt_of_not_ge hlt
  have hpos : 0 < (a - b) * ((a + b / 2) ^ 2 + 3 * b ^ 2 / 4) := by
    have h1 : 0 < a - b := by linarith
    have h2 : 0 < (a + b / 2) ^ 2 + 3 * b ^ 2 / 4 := by
      by_cases hb0 : b = 0
      · subst hb0; nlinarith
      · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
        nlinarith [sq_nonneg (a + b / 2)]
    exact mul_pos h1 h2
  have hid : (a - b) * ((a + b / 2) ^ 2 + 3 * b ^ 2 / 4) = a ^ 3 - b ^ 3 := by ring
  linarith

lemma le_of_pow_four_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) :
    a ≤ b := by
  by_contra hlt
  have hlt' : b < a := lt_of_not_ge hlt
  have h1 : 0 < a - b := by linarith
  have h2 : 0 < a + b := by linarith
  have h3 : 0 < a ^ 2 + b ^ 2 := by nlinarith
  have hpos : 0 < (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) :=
    mul_pos h1 (mul_pos h2 h3)
  have hid : (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) = a ^ 4 - b ^ 4 := by ring
  linarith

lemma young_two_one_three {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : w ^ 3 ≤ u ^ 2 * v) :
    w ≤ (2 / 3 : ℝ) * u + (1 / 3 : ℝ) * v := by
  have hpoly : 27 * (u ^ 2 * v) ≤ (2 * u + v) ^ 3 := by
    have : 0 ≤ (v - u) ^ 2 * (v + 8 * u) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have hcube : (3 * w) ^ 3 ≤ (2 * u + v) ^ 3 := by nlinarith
  have hle : 3 * w ≤ 2 * u + v :=
    le_of_cube_le_cube (by linarith) (by linarith) hcube
  linarith

lemma young_three_one_four {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : w ^ 4 ≤ u ^ 3 * v) :
    w ≤ (3 / 4 : ℝ) * u + (1 / 4 : ℝ) * v := by
  have hpoly : 256 * (u ^ 3 * v) ≤ (3 * u + v) ^ 4 := by
    have : 0 ≤ (v - u) ^ 2 * (v ^ 2 + 14 * u * v + 81 * u ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg v, sq_nonneg u])
    nlinarith
  have hpow4 : (4 * w) ^ 4 ≤ (3 * u + v) ^ 4 := by nlinarith
  have hle : 4 * w ≤ 3 * u + v :=
    le_of_pow_four_le (by linarith) (by linarith) hpow4
  linarith

lemma cube_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have : 0 ≤ 3 * (a - b) ^ 2 * (a + b) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  nlinarith

lemma rpow_three_halves_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ (3 / 2 : ℝ) ≤
      16 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) + c ^ (3 / 2 : ℝ)) := by
  let x : ℝ := Real.sqrt a
  let y : ℝ := Real.sqrt b
  let z : ℝ := Real.sqrt c
  have hx : 0 ≤ x := Real.sqrt_nonneg a
  have hy : 0 ≤ y := Real.sqrt_nonneg b
  have hz : 0 ≤ z := Real.sqrt_nonneg c
  have hsum_sq : a + b + c ≤ (x + y + z) ^ 2 := by
    have ha_eq : x ^ 2 = a := Real.sq_sqrt ha
    have hb_eq : y ^ 2 = b := Real.sq_sqrt hb
    have hc_eq : z ^ 2 = c := Real.sq_sqrt hc
    nlinarith
  have h1 : (a + b + c) ^ (3 / 2 : ℝ) ≤ ((x + y + z) ^ 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hsum_sq (by norm_num)
  have h2 : ((x + y + z) ^ 2) ^ (3 / 2 : ℝ) = (x + y + z) ^ 3 := by
    have h23 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [← Real.rpow_natCast (x + y + z) 2, ← Real.rpow_mul (by linarith : 0 ≤ x + y + z),
      h23, Real.rpow_natCast]
  have h3 : (x + y + z) ^ 3 ≤ 16 * (x ^ 3 + y ^ 3 + z ^ 3) := by
    have hxy := cube_add_le hx hy
    have hxyz := cube_add_le (by linarith : 0 ≤ x + y) hz
    nlinarith [pow_nonneg hz 3]
  have hcube_sqrt : ∀ {w : ℝ}, 0 ≤ w → (Real.sqrt w) ^ 3 = w ^ (3 / 2 : ℝ) := by
    intro w hw
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (w ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hw]
    norm_num
  rw [hcube_sqrt ha, hcube_sqrt hb, hcube_sqrt hc] at h3
  linarith

lemma volume_real_ball (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = (4 * Real.pi / 3) * r ^ 3 := by
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

variable {T : Fin 3 → Fin 3 → (Space → ℝ) → (Space → ℝ)}
variable {C_b C_e C_χ C_en A R : ℝ}
variable {U : Velocity} {P P₀ : Pressure} {b V e w : Velocity} {χ : Space → ℝ}

/-- Bound on `∫_{B_R} ‖V t x‖³ dx ≤ C A³` derived from `U ∈ L^∞ L³(B_{2R})` and (6.1). -/
lemma LocalRescaledSetup.V_cubeMass_ball_R
    (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ)
    {t : ℝ} (ht : t ∈ Icc (-1) 0) :
    IntegrableOn (fun x => ‖V t x‖ ^ 3) (ball 0 R) volume ∧
    (∫ x in ball 0 R, ‖V t x‖ ^ 3) ≤ (4 + 32 * (4 * Real.pi / 3) * C_b ^ 3) * A ^ 3 := by
  have hR_pos : 0 < R := by linarith [H.hR100]
  have hB_sub : closedBall (0 : Space) R ⊆ ball 0 (2 * R) :=
    closedBall_subset_ball (by linarith)
  have hV_cont : ContinuousOn (fun x => ‖V t x‖ ^ 3) (closedBall 0 R) :=
    (((smooth_slice_contDiffOn H.V_smooth ht).continuousOn.mono hB_sub).norm).pow 3
  have hV_int : IntegrableOn (fun x => ‖V t x‖ ^ 3) (ball 0 R) volume :=
    (hV_cont.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  refine ⟨hV_int, ?_⟩
  have hU_int_2R := (H.crit t ht).1
  have hU_le_2R := (H.crit t ht).2
  have hU_int : IntegrableOn (fun x => ‖U t x‖ ^ 3) (ball 0 R) volume :=
    hU_int_2R.mono_set (ball_subset_ball (by linarith))
  have hU_le : (∫ x in ball 0 R, ‖U t x‖ ^ 3) ≤ A ^ 3 := by
    refine (setIntegral_mono_set hU_int_2R
      (Eventually.of_forall fun x => pow_nonneg (norm_nonneg _) 3)
      (Eventually.of_forall (ball_subset_ball (by linarith)))).trans hU_le_2R
  have hb_int : IntegrableOn (fun x => (2 * C_b * (A / R)) ^ 3) (ball (0 : Space) R) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hpw : ∀ x ∈ ball (0 : Space) R,
      ‖V t x‖ ^ 3 ≤ 4 * ‖U t x‖ ^ 3 + 4 * (2 * C_b * (A / R)) ^ 3 := by
    intro x hx
    have hb_le := (H.b_pointwise_bounds ht hx).1
    have hCb_nn : 0 ≤ 2 * C_b * (A / R) := by
      have hCb := H.hCb_pos
      have hA : 0 < A := by linarith [H.hA]
      positivity
    have hV_norm : ‖V t x‖ ≤ ‖U t x‖ + 2 * C_b * (A / R) := by
      rw [H.V_def t x]
      exact (norm_add_le _ _).trans (add_le_add_right hb_le _)
    have hcube := (pow_le_pow_left₀ (norm_nonneg _) hV_norm 3).trans
      (cube_add_le (norm_nonneg _) hCb_nn)
    linarith
  have hrhs_int : IntegrableOn (fun x => 4 * ‖U t x‖ ^ 3 + 4 * (2 * C_b * (A / R)) ^ 3)
      (ball 0 R) volume := (hU_int.const_mul 4).add (hb_int.const_mul 4)
  calc (∫ x in ball 0 R, ‖V t x‖ ^ 3)
      ≤ ∫ x in ball 0 R, (4 * ‖U t x‖ ^ 3 + 4 * (2 * C_b * (A / R)) ^ 3) :=
        setIntegral_mono_on hV_int hrhs_int measurableSet_ball hpw
    _ = 4 * (∫ x in ball 0 R, ‖U t x‖ ^ 3) +
        volume.real (ball (0 : Space) R) * (4 * (2 * C_b * (A / R)) ^ 3) := by
        rw [integral_add (hU_int.const_mul 4) (hb_int.const_mul 4), integral_const_mul,
          setIntegral_const, smul_eq_mul]
    _ ≤ 4 * A ^ 3 + ((4 * Real.pi / 3) * R ^ 3) * (4 * (2 * C_b * (A / R)) ^ 3) := by
        rw [volume_real_ball 0 hR_pos.le]
        gcongr
    _ = (4 + 32 * (4 * Real.pi / 3) * C_b ^ 3) * A ^ 3 := by
        field_simp [hR_pos.ne']
        ring

/-- Calderón–Zygmund `L^(3/2)(ℝ³)` bound for the double Riesz sum applied to `(U(t) ⊗ U(t)) 1_S`
on any measurable subset `S ⊆ B_{2R}`. -/
lemma LocalRescaledSetup.riesz_subset_L32_bound
    (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ)
    {C_cz : ℝ≥0}
    (hcz : ∀ (i j : Fin 3) (f : Space → ℝ),
      MemLp f (3 / 2 : ℝ≥0∞) volume →
      AEStronglyMeasurable (T i j f) volume ∧
      eLpNorm (T i j f) (3 / 2 : ℝ≥0∞) volume ≤ C_cz * eLpNorm f (3 / 2 : ℝ≥0∞) volume)
    {t : ℝ} (ht : t ∈ Icc (-1) 0) {S : Set Space} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ ball 0 (2 * R)) :
    let P_S : Space → ℝ := fun x =>
      ∑ i : Fin 3, ∑ j : Fin 3, T i j (S.indicator (fun z => U t z i * U t z j)) x
    MemLp P_S (3 / 2 : ℝ≥0∞) volume ∧
    (∫ x : Space, |P_S x| ^ (3 / 2 : ℝ)) ≤
      (9 * (C_cz : ℝ) + 1) ^ (3 / 2 : ℝ) * ∫ z in S, ‖U t z‖ ^ 3 := by
  intro P_S
  have hU_int_S : IntegrableOn (fun z => ‖U t z‖ ^ 3) S volume :=
    (H.crit t ht).1.mono_set hS_sub
  have hU_cont : ContinuousOn (U t) (ball 0 (2 * R)) :=
    (smooth_slice_contDiffOn H.sol.velocity ht).continuousOn
  have hp_one : (1 : ℝ≥0∞) ≤ (3 / 2 : ℝ≥0∞) := by
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
    have h2 : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp0 : (3 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hp_toReal : (3 / 2 : ℝ≥0∞).toReal = (3 / 2 : ℝ) := by norm_num
  let f_ij : Fin 3 → Fin 3 → Space → ℝ :=
    fun i j => S.indicator (fun z => U t z i * U t z j)
  have hf_mem_and_bound : ∀ i j : Fin 3,
      MemLp (f_ij i j) (3 / 2 : ℝ≥0∞) volume ∧
      eLpNorm (f_ij i j) (3 / 2 : ℝ≥0∞) volume ≤
        ENNReal.ofReal ((∫ z in S, ‖U t z‖ ^ 3) ^ (2 / 3 : ℝ)) := by
    intro i j
    have hf_meas : AEStronglyMeasurable (f_ij i j) volume := by
      have hcont_on : ContinuousOn (fun z => U t z i * U t z j) S := by
        let pi : Space →L[ℝ] ℝ := EuclideanSpace.proj i
        let pj : Space →L[ℝ] ℝ := EuclideanSpace.proj j
        exact ((pi.continuous.comp_continuousOn hU_cont).mul
          (pj.continuous.comp_continuousOn hU_cont)).mono hS_sub
      exact (aestronglyMeasurable_indicator_iff hS_meas).2 (hcont_on.aestronglyMeasurable hS_meas)
    have hpw_dom : ∀ z : Space, |f_ij i j z| ^ (3 / 2 : ℝ) ≤
        S.indicator (fun w => ‖U t w‖ ^ 3) z := by
      intro z
      by_cases hz : z ∈ S
      · simp only [f_ij, indicator_of_mem hz]
        have h1 : |U t z i * U t z j| ≤ ‖U t z‖ ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (norm_coord_le (U t z) i) (norm_coord_le (U t z) j)
            (abs_nonneg _) (norm_nonneg _)
        calc |U t z i * U t z j| ^ (3 / 2 : ℝ)
            ≤ (‖U t z‖ ^ 2) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
          _ = ‖U t z‖ ^ 3 := by
              have h23 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
              rw [← Real.rpow_natCast ‖U t z‖ 2, ← Real.rpow_mul (norm_nonneg _),
                h23, Real.rpow_natCast]
      · simp [f_ij, indicator_of_notMem hz]
    have hint_dom : Integrable (S.indicator (fun w => ‖U t w‖ ^ 3)) volume :=
      (integrable_indicator_iff hS_meas).2 hU_int_S
    have hint_rpow : Integrable (fun z => ‖f_ij i j z‖ ^ (3 / 2 : ℝ)) volume := by
      have hrpow_meas : AEStronglyMeasurable (fun z => ‖f_ij i j z‖ ^ (3 / 2 : ℝ)) volume :=
        ((continuous_norm : Continuous (fun r : ℝ => ‖r‖)).rpow_const
          (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable hf_meas
      refine Integrable.mono' hint_dom hrpow_meas (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
      exact hpw_dom z
    have hmem : MemLp (f_ij i j) (3 / 2 : ℝ≥0∞) volume := by
      rw [← integrable_norm_rpow_iff hf_meas hp0 hptop, hp_toReal]
      exact hint_rpow
    refine ⟨hmem, ?_⟩
    rw [MemLp.eLpNorm_eq_integral_rpow_norm hp0 hptop hmem, hp_toReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_int : (∫ z : Space, ‖f_ij i j z‖ ^ (3 / 2 : ℝ)) ≤ ∫ z in S, ‖U t z‖ ^ 3 := by
      rw [← integral_indicator hS_meas]
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) hint_dom
        (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hpw_dom z)
    simpa [one_div] using Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hle_int
      (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ)⁻¹)
  let B_val : ℝ≥0∞ := ENNReal.ofReal ((∫ z in S, ‖U t z‖ ^ 3) ^ (2 / 3 : ℝ))
  have hT_mem : ∀ i j : Fin 3,
      MemLp (T i j (f_ij i j)) (3 / 2 : ℝ≥0∞) volume ∧
      eLpNorm (T i j (f_ij i j)) (3 / 2 : ℝ≥0∞) volume ≤ C_cz * B_val := by
    intro i j
    obtain ⟨hm, hb⟩ := hf_mem_and_bound i j
    obtain ⟨hmeas, hcz_le⟩ := hcz i j (f_ij i j) hm
    have hmul_le : (C_cz : ℝ≥0∞) * eLpNorm (f_ij i j) (3 / 2 : ℝ≥0∞) volume ≤ C_cz * B_val := by
      gcongr
    have hlt : eLpNorm (T i j (f_ij i j)) (3 / 2 : ℝ≥0∞) volume < ⊤ :=
      lt_of_le_of_lt (hcz_le.trans hmul_le)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp0).2 hlt, hcz_le.trans hmul_le⟩
  let g_flat : Fin 3 × Fin 3 → Space → ℝ := fun p x => T p.1 p.2 (f_ij p.1 p.2) x
  have hPS_eq : P_S = ∑ p : Fin 3 × Fin 3, g_flat p := by
    ext x
    simp only [P_S, g_flat, f_ij, Finset.sum_apply, Fintype.sum_prod_type]
  have hPS_mem : MemLp P_S (3 / 2 : ℝ≥0∞) volume := by
    have hrow : ∀ i : Fin 3,
        MemLp (fun x => ∑ j : Fin 3, T i j (f_ij i j) x) (3 / 2 : ℝ≥0∞) volume := by
      intro i
      simp_rw [Fin.sum_univ_three]
      exact (((hT_mem i 0).1.add (hT_mem i 1).1).add (hT_mem i 2).1)
    have htot : MemLp (fun x => ∑ i : Fin 3, ∑ j : Fin 3, T i j (f_ij i j) x)
        (3 / 2 : ℝ≥0∞) volume := by
      simp only [Fin.sum_univ_three] at hrow ⊢
      exact ((hrow 0).add (hrow 1)).add (hrow 2)
    exact htot
  refine ⟨hPS_mem, ?_⟩
  have hsum_norm : eLpNorm P_S (3 / 2 : ℝ≥0∞) volume ≤ 9 * (C_cz : ℝ≥0∞) * B_val := by
    rw [hPS_eq]
    calc eLpNorm (∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), g_flat p) (3 / 2 : ℝ≥0∞) volume
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
            eLpNorm (g_flat p) (3 / 2 : ℝ≥0∞) volume :=
          eLpNorm_sum_le hp_one
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), ((C_cz : ℝ≥0∞) * B_val) :=
          Finset.sum_le_sum fun p _ => (hT_mem p.1 p.2).2
      _ = 9 * (C_cz : ℝ≥0∞) * B_val := by
          rw [Finset.sum_const, Finset.card_univ]
          have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
          rw [hcard]
          simp [mul_assoc]
  have hint_U_nn : 0 ≤ ∫ z in S, ‖U t z‖ ^ 3 :=
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 3
  have hfin_rhs : 9 * (C_cz : ℝ≥0∞) * B_val ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  have htoReal := (ENNReal.toReal_le_toReal hPS_mem.eLpNorm_ne_top hfin_rhs).2 hsum_norm
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_U_nn _)] at htoReal
  have hcoef : ((9 : ℝ≥0∞).toReal * (C_cz : ℝ≥0∞).toReal) ≤ 9 * (C_cz : ℝ) + 1 := by
    have : ((9 : ℝ≥0∞).toReal * (C_cz : ℝ≥0∞).toReal) = 9 * (C_cz : ℝ) := by simp
    linarith
  have hnorm_le : (eLpNorm P_S (3 / 2 : ℝ≥0∞) volume).toReal ≤
      (9 * (C_cz : ℝ) + 1) * (∫ z in S, ‖U t z‖ ^ 3) ^ (2 / 3 : ℝ) :=
    htoReal.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hint_U_nn _))
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hnorm_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hlhs_eq : ((eLpNorm P_S (3 / 2 : ℝ≥0∞) volume).toReal) ^ (3 / 2 : ℝ) =
      ∫ x : Space, |P_S x| ^ (3 / 2 : ℝ) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm hp0 hptop hPS_mem, hp_toReal]
    have hnn : 0 ≤ ∫ x : Space, ‖P_S x‖ ^ (3 / 2 : ℝ) :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn]
    norm_num
  rw [hlhs_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hint_U_nn _),
    ← Real.rpow_mul hint_U_nn] at hrpow
  norm_num at hrpow
  exact hrpow

/-- Consequence for `P₀`: `∫_{B_R} |P₀(t, x)|^(3/2) dx ≤ C A³`. -/
lemma LocalRescaledSetup.P₀_L32_ball_R
    (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ)
    {C_cz : ℝ≥0}
    (hcz : ∀ (i j : Fin 3) (f : Space → ℝ),
      MemLp f (3 / 2 : ℝ≥0∞) volume →
      AEStronglyMeasurable (T i j f) volume ∧
      eLpNorm (T i j f) (3 / 2 : ℝ≥0∞) volume ≤ C_cz * eLpNorm f (3 / 2 : ℝ≥0∞) volume)
    {t : ℝ} (ht : t ∈ Icc (-1) 0) :
    (∫ x in ball 0 R, |P₀ t x| ^ (3 / 2 : ℝ)) ≤
      (9 * (C_cz : ℝ) + 1) ^ (3 / 2 : ℝ) * A ^ 3 := by
  obtain ⟨hmem_PS, hle_PS⟩ := H.riesz_subset_L32_bound hcz ht measurableSet_ball Subset.rfl
  let P_S : Space → ℝ := fun x =>
    ∑ i : Fin 3, ∑ j : Fin 3, T i j ((ball 0 (2 * R)).indicator (fun z => U t z i * U t z j)) x
  have hae : P₀ t =ᵐ[volume] P_S := H.P₀_riesz t ht
  have hint_PS : Integrable (fun x => |P_S x| ^ (3 / 2 : ℝ)) volume := by
    have := hmem_PS.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs] using this
  have hae_rpow : (fun x => |P₀ t x| ^ (3 / 2 : ℝ)) =ᵐ[volume]
      (fun x => |P_S x| ^ (3 / 2 : ℝ)) := by
    filter_upwards [hae] with x hx; rw [hx]
  have hint_P0 : Integrable (fun x => |P₀ t x| ^ (3 / 2 : ℝ)) volume :=
    hint_PS.congr hae_rpow.symm
  calc (∫ x in ball 0 R, |P₀ t x| ^ (3 / 2 : ℝ))
      ≤ ∫ x : Space, |P₀ t x| ^ (3 / 2 : ℝ) :=
        setIntegral_le_integral hint_P0
          (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    _ = ∫ x : Space, |P_S x| ^ (3 / 2 : ℝ) := integral_congr_ae hae_rpow
    _ ≤ (9 * (C_cz : ℝ) + 1) ^ (3 / 2 : ℝ) * ∫ z in ball 0 (2 * R), ‖U t z‖ ^ 3 := hle_PS
    _ ≤ (9 * (C_cz : ℝ) + 1) ^ (3 / 2 : ℝ) * A ^ 3 :=
        mul_le_mul_of_nonneg_left (H.crit t ht).2 (by positivity)

/-- Initial slice `L⁶(B_{3R/4})` bound (Section 6):
for any `s ∈ [-7/8, 0]` with `‖χ ∇w(s)‖₂ ≤ K`, Sobolev applied to `χ w(s)` and the heat bounds
yield `‖V(s)‖_{L⁶(B_{3R/4})} + ‖U(s)‖_{L⁶(B_{3R/4})} ≤ C (K + A)`. -/
lemma exists_initial_slice_L6_bound (C_b C_e C_χ : ℝ) :
    ∃ C_init : ℝ, 0 < C_init ∧
      ∀ {T : Fin 3 → Fin 3 → (Space → ℝ) → (Space → ℝ)} {C_en A R : ℝ}
        {U : Velocity} {P P₀ : Pressure} {b V e w : Velocity} {χ : Space → ℝ}
        (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ)
        {s K : ℝ} (hs : s ∈ Icc (-7 / 8 : ℝ) 0) (hK_nn : 0 ≤ K)
        (hgrad_K : (∫ x : Space, (χ x) ^ 2 * gradSq (w s) x) ≤ K ^ 2),
        (∫ x in ball 0 (3 * R / 4), ‖V s x‖ ^ 6) ≤ (C_init * (K + A)) ^ 6 ∧
        (eLpNorm (V s) 6 (volume.restrict (ball 0 (3 * R / 4)))).toReal +
          (eLpNorm (U s) 6 (volume.restrict (ball 0 (3 * R / 4)))).toReal ≤
            2 * C_init * (K + A) := by
  obtain ⟨C_gns, hCgns_pos, hGNS⟩ := exists_gns_space_const
  let C_V3 : ℝ := 4 + 32 * (4 * Real.pi / 3) * |C_b| ^ 3
  let C_w2 : ℝ := 2 * (C_V3 + 4 * Real.pi / 3) + 2 * (|C_e| ^ 3 + 4 * Real.pi / 3)
  let C_w6 : ℝ := C_gns * (Real.sqrt 2 + |C_χ| * Real.sqrt (2 * C_w2))
  let C_init : ℝ := C_w6 + 2 * |C_e| + 2 * |C_b| * (4 * Real.pi / 3) ^ (1 / 6 : ℝ) + 1
  refine ⟨C_init, by positivity, ?_⟩
  intro T C_en A R U P P₀ b V e w χ H s K hs hK_nn hgrad_K
  have hs_Ioc : s ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith [hs.1], hs.2⟩
  have hs_Icc : s ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hs.1], hs.2⟩
  have hR_pos : 0 < R := by linarith [H.hR100]
  have hA_pos : 0 < A := by linarith [H.hA]
  have hKA_pos : 0 < K + A := by linarith
  have hCb_abs : C_b = |C_b| := (abs_of_pos H.hCb_pos).symm
  have hCe_abs : C_e = |C_e| := (abs_of_pos H.hCe_pos).symm
  have hCχ_abs : C_χ = |C_χ| := (abs_of_pos H.hCχ_pos).symm
  have hB34_R : ball (0 : Space) (3 * R / 4) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hBR_2R : ball (0 : Space) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  have hclR_2R : closedBall (0 : Space) R ⊆ ball 0 (2 * R) := closedBall_subset_ball (by linarith)
  let W_loc : Space → Space := fun x => V s x - e s x
  have hW_cd : ContDiffOn ℝ ∞ W_loc (ball 0 R) :=
    ((smooth_slice_contDiffOn H.V_smooth hs_Icc).sub
      (smooth_slice_contDiffOn H.e_smooth hs_Ioc)).mono hBR_2R
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      ((subset_tsupport χ).trans (H.χ_supp.trans ball_subset_closedBall))
  obtain ⟨hg_cd, hg_cs⟩ := contDiff_mul_of_tsupport_subset isOpen_ball
    (H.χ_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)) hχ_cs H.χ_supp
    (hW_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _))
  let g : Space → Space := fun x => χ x • W_loc x
  obtain ⟨hg_mem6, hg_L6⟩ := hGNS g hg_cd hg_cs
  have hw_eq_nhds : ∀ x ∈ ball (0 : Space) R, w s =ᶠ[𝓝 x] W_loc := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact H.w_def s hs_Icc z hz
  have hgrad_g_pw : ∀ x : Space,
      gradSq g x ≤ 2 * (C_χ / R) ^ 2 * (ball (0 : Space) R).indicator (fun z => ‖W_loc z‖ ^ 2) x +
        2 * ((χ x) ^ 2 * gradSq (w s) x) := by
    intro x
    by_cases hx : x ∈ ball (0 : Space) R
    · have hdχ : DifferentiableAt ℝ χ x :=
        (H.χ_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).differentiable one_ne_zero x
      have hdW : DifferentiableAt ℝ W_loc x :=
        (hW_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
      have hdx_g : ∀ i : Fin 3, dx g i x = dx χ i x • W_loc x + χ x • dx (w s) i x := by
        intro i
        have hsm : fderiv ℝ (fun z => χ z • W_loc z) x = _ :=
          (hdχ.hasFDerivAt.smul hdW.hasFDerivAt).fderiv
        have hweq : fderiv ℝ (w s) x = fderiv ℝ W_loc x := (hw_eq_nhds x hx).fderiv_eq
        change (fderiv ℝ (fun z => χ z • W_loc z) x) (direction i) = _
        rw [hsm, dx, dx, hweq]
        simp [add_comm]
      have hsum_le : gradSq g x ≤
          ∑ i : Fin 3, (2 * ((dx χ i x) ^ 2 * ‖W_loc x‖ ^ 2) +
            2 * ((χ x) ^ 2 * ‖dx (w s) i x‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hdx_g i]
        have htri : ‖dx χ i x • W_loc x + χ x • dx (w s) i x‖ ≤
            |dx χ i x| * ‖W_loc x‖ + |χ x| * ‖dx (w s) i x‖ := by
          refine (norm_add_le _ _).trans ?_
          simp [norm_smul, Real.norm_eq_abs]
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 : (|dx χ i x| * ‖W_loc x‖ + |χ x| * ‖dx (w s) i x‖) ^ 2 ≤
            2 * ((dx χ i x) ^ 2 * ‖W_loc x‖ ^ 2) + 2 * ((χ x) ^ 2 * ‖dx (w s) i x‖ ^ 2) := by
          have := sq_nonneg (|dx χ i x| * ‖W_loc x‖ - |χ x| * ‖dx (w s) i x‖)
          have ha1 : |dx χ i x| ^ 2 = (dx χ i x) ^ 2 := sq_abs _
          have ha2 : |χ x| ^ 2 = (χ x) ^ 2 := sq_abs _
          nlinarith
        exact hsq1.trans hsq2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum] at hsum_le
      have hgradχ_sq : ∑ i : Fin 3, (dx χ i x) ^ 2 ≤ (C_χ / R) ^ 2 := by
        rw [← norm_grad_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (H.χ_grad x) 2
      simp only [indicator_of_mem hx, gradSq]
      refine hsum_le.trans ?_
      nlinarith [hgradχ_sq, sq_nonneg ‖W_loc x‖]
    · have hnot : x ∉ tsupport χ := fun h => hx (H.χ_supp h)
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have heq_g : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with z hz
        have hz0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp only [g, hz0, zero_smul, Pi.zero_apply]
      have hgs0 : gradSq g x = 0 := by simp [gradSq, dx, heq_g.fderiv_eq]
      simp only [hgs0, indicator_of_notMem hx, not_false_eq_true, hχ0, mul_zero, sq, zero_mul,
        add_zero, le_rfl]
  have hW_L2 : IntegrableOn (fun x => ‖W_loc x‖ ^ 2) (ball 0 R) volume ∧
      (∫ x in ball 0 R, ‖W_loc x‖ ^ 2) ≤ C_w2 * R * A ^ 2 := by
    have hW_cont_cl : ContinuousOn (fun x => ‖W_loc x‖ ^ 2) (closedBall 0 R) :=
      ((((smooth_slice_contDiffOn H.V_smooth hs_Icc).sub
        (smooth_slice_contDiffOn H.e_smooth hs_Ioc)).continuousOn.mono hclR_2R).norm).pow 2
    have hW_int2 : IntegrableOn (fun x => ‖W_loc x‖ ^ 2) (ball 0 R) volume :=
      (hW_cont_cl.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    refine ⟨hW_int2, ?_⟩
    obtain ⟨hV_int3, hV_le3⟩ := H.V_cubeMass_ball_R hs_Icc
    obtain ⟨he_mem3, he_le3⟩ := H.e_L3 s hs_Icc
    have he_int3 : IntegrableOn (fun x => ‖e s x‖ ^ 3) (ball 0 R) volume := by
      have := he_mem3.integrable_norm_rpow (by norm_num) (by norm_num)
      have h3 : (3 : ℝ≥0∞).toReal = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3] at this
      simp only [Real.rpow_natCast] at this
      exact this
    have he_mass3 : (∫ x in ball 0 R, ‖e s x‖ ^ 3) ≤ (C_e * A) ^ 3 := by
      have hrp := pow_le_pow_left₀ ENNReal.toReal_nonneg he_le3 3
      rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) he_mem3,
        show (3 : ℝ≥0∞).toReal = (3 : ℝ) by norm_num] at hrp
      have hnn : 0 ≤ ∫ x in ball 0 R, ‖e s x‖ ^ (3 : ℝ) :=
        integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast _ 3,
        ← Real.rpow_mul hnn] at hrp
      norm_num at hrp
      exact hrp
    have hconst_int : IntegrableOn (fun _ : Space => A ^ 2 / R ^ 2) (ball 0 R) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hpw_W2 : ∀ x ∈ ball (0 : Space) R,
        ‖W_loc x‖ ^ 2 ≤
          2 * ((R / A) * ‖V s x‖ ^ 3 + A ^ 2 / R ^ 2) +
            2 * ((R / A) * ‖e s x‖ ^ 3 + A ^ 2 / R ^ 2) := by
      intro x _
      have h1 : ‖W_loc x‖ ^ 2 ≤ 2 * ‖V s x‖ ^ 2 + 2 * ‖e s x‖ ^ 2 := by
        have htri : ‖W_loc x‖ ≤ ‖V s x‖ + ‖e s x‖ := norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖V s x‖ - ‖e s x‖)]
      let S_sc : ℝ := A / R
      have hS_pos : 0 < S_sc := div_pos hA_pos hR_pos
      have hyV : ‖V s x‖ ^ 2 ≤ (R / A) * ‖V s x‖ ^ 3 + A ^ 2 / R ^ 2 := by
        have hu := sq_le_cube_add_one (div_nonneg (norm_nonneg (V s x)) hS_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hu (sq_nonneg S_sc)
        have hEq1 : S_sc ^ 2 * (‖V s x‖ / S_sc) ^ 2 = ‖V s x‖ ^ 2 := by
          field_simp [hS_pos.ne']
        have hEq2 : S_sc ^ 2 * ((‖V s x‖ / S_sc) ^ 3 + 1) =
            (R / A) * ‖V s x‖ ^ 3 + A ^ 2 / R ^ 2 := by
          simp only [S_sc]
          field_simp [hA_pos.ne', hR_pos.ne']
        linarith
      have hye : ‖e s x‖ ^ 2 ≤ (R / A) * ‖e s x‖ ^ 3 + A ^ 2 / R ^ 2 := by
        have hu := sq_le_cube_add_one (div_nonneg (norm_nonneg (e s x)) hS_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hu (sq_nonneg S_sc)
        have hEq1 : S_sc ^ 2 * (‖e s x‖ / S_sc) ^ 2 = ‖e s x‖ ^ 2 := by
          field_simp [hS_pos.ne']
        have hEq2 : S_sc ^ 2 * ((‖e s x‖ / S_sc) ^ 3 + 1) =
            (R / A) * ‖e s x‖ ^ 3 + A ^ 2 / R ^ 2 := by
          simp only [S_sc]
          field_simp [hA_pos.ne', hR_pos.ne']
        linarith
      linarith
    have hint_rhs1 : IntegrableOn (fun x => (R / A) * ‖V s x‖ ^ 3 + A ^ 2 / R ^ 2)
        (ball 0 R) volume := (hV_int3.const_mul (R / A)).add hconst_int
    have hint_rhs2 : IntegrableOn (fun x => (R / A) * ‖e s x‖ ^ 3 + A ^ 2 / R ^ 2)
        (ball 0 R) volume := (he_int3.const_mul (R / A)).add hconst_int
    have hint_rhs12 : IntegrableOn
        (fun x => 2 * ((R / A) * ‖V s x‖ ^ 3 + A ^ 2 / R ^ 2) +
          2 * ((R / A) * ‖e s x‖ ^ 3 + A ^ 2 / R ^ 2)) (ball 0 R) volume :=
      (hint_rhs1.const_mul 2).add (hint_rhs2.const_mul 2)
    calc (∫ x in ball 0 R, ‖W_loc x‖ ^ 2)
        ≤ ∫ x in ball 0 R, (2 * ((R / A) * ‖V s x‖ ^ 3 + A ^ 2 / R ^ 2) +
            2 * ((R / A) * ‖e s x‖ ^ 3 + A ^ 2 / R ^ 2)) :=
          setIntegral_mono_on hW_int2 hint_rhs12 measurableSet_ball hpw_W2
      _ = 2 * ((R / A) * (∫ x in ball 0 R, ‖V s x‖ ^ 3) +
            volume.real (ball (0 : Space) R) * (A ^ 2 / R ^ 2)) +
          2 * ((R / A) * (∫ x in ball 0 R, ‖e s x‖ ^ 3) +
            volume.real (ball (0 : Space) R) * (A ^ 2 / R ^ 2)) := by
          rw [integral_add (hint_rhs1.const_mul 2) (hint_rhs2.const_mul 2),
            integral_const_mul, integral_const_mul,
            integral_add (hV_int3.const_mul (R / A)) hconst_int,
            integral_add (he_int3.const_mul (R / A)) hconst_int,
            integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
      _ ≤ 2 * ((R / A) * (C_V3 * A ^ 3) + ((4 * Real.pi / 3) * R ^ 3) * (A ^ 2 / R ^ 2)) +
          2 * ((R / A) * ((|C_e| * A) ^ 3) + ((4 * Real.pi / 3) * R ^ 3) * (A ^ 2 / R ^ 2)) := by
          rw [volume_real_ball 0 hR_pos.le, ← hCe_abs]
          have hV_le3' : (∫ x in ball 0 R, ‖V s x‖ ^ 3) ≤ C_V3 * A ^ 3 := by
            simpa [C_V3, ← hCb_abs] using hV_le3
          gcongr
      _ = C_w2 * R * A ^ 2 := by
          simp only [C_w2]
          field_simp [hA_pos.ne', hR_pos.ne']
  have hint_χw : Integrable (fun x => (χ x) ^ 2 * gradSq (w s) x) volume := by
    have hpeq : (fun x => (χ x) ^ 2 * gradSq (w s) x) =
        fun x => (χ x) ^ 2 * gradSq W_loc x := by
      ext x
      by_cases hx : x ∈ ball (0 : Space) R
      · have hweq := hw_eq_nhds x hx
        have hgs : gradSq (w s) x = gradSq W_loc x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dx, dx, hweq.fderiv_eq]
        rw [hgs]
      · have hnot : x ∉ tsupport χ := fun h => hx (H.χ_supp h)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hpeq]
    have hgs_cont : ContinuousOn (fun x => gradSq W_loc x) (ball 0 R) := by
      refine continuousOn_fin3_sum_vec fun i => ?_
      exact (((hW_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuousOn_fderiv_of_isOpen
        isOpen_ball le_rfl).clm_apply continuousOn_const).norm.pow 2
    have hχ2_supp : HasCompactSupport (fun x => (χ x) ^ 2) := hχ_cs.mul_left
    have hχ2_sub : tsupport (fun x => (χ x) ^ 2) ⊆ ball 0 R := by
      refine (closure_mono ?_).trans H.χ_supp
      intro z hz; rw [Function.mem_support] at hz ⊢; exact fun h0 => hz (by simp [h0])
    exact integrable_cutoff_mul_on isOpen_ball (H.χ_smooth.continuous.pow 2) hχ2_supp hχ2_sub hgs_cont
  have hint_grad_g : Integrable (fun x => gradSq g x) volume := by
    have hcont : Continuous (fun x => gradSq g x) :=
      continuous_fin3_sum fun i =>
        (((hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2)
    have hcs : HasCompactSupport (fun x => gradSq g x) := by
      refine HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact ?_
      intro x hx; rw [Function.mem_support] at hx
      by_contra hnot
      have heq : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      exact hx (by simp [gradSq, dx, heq.fderiv_eq])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_indW2 : Integrable ((ball (0 : Space) R).indicator (fun z => ‖W_loc z‖ ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_ball).2 hW_L2.1
  have hgrad_g_int : (∫ x : Space, gradSq g x) ≤
      2 * K ^ 2 + 2 * C_w2 * C_χ ^ 2 * A ^ 2 := by
    calc (∫ x : Space, gradSq g x)
        ≤ ∫ x : Space, (2 * (C_χ / R) ^ 2 *
            (ball (0 : Space) R).indicator (fun z => ‖W_loc z‖ ^ 2) x +
              2 * ((χ x) ^ 2 * gradSq (w s) x)) :=
          integral_mono hint_grad_g
            ((hint_indW2.const_mul (2 * (C_χ / R) ^ 2)).add (hint_χw.const_mul 2)) hgrad_g_pw
      _ = 2 * (C_χ / R) ^ 2 * (∫ x in ball 0 R, ‖W_loc x‖ ^ 2) +
            2 * (∫ x : Space, (χ x) ^ 2 * gradSq (w s) x) := by
          rw [integral_add (hint_indW2.const_mul _) (hint_χw.const_mul 2),
            integral_const_mul, integral_const_mul, integral_indicator measurableSet_ball]
      _ ≤ 2 * (C_χ / R) ^ 2 * (C_w2 * R * A ^ 2) + 2 * K ^ 2 := by
          gcongr
          exact hW_L2.2
      _ ≤ 2 * (C_χ / R) ^ 2 * (C_w2 * R ^ 2 * A ^ 2) + 2 * K ^ 2 := by
          have hR1 : R ≤ R ^ 2 := by nlinarith [H.hR100]
          have hCw2_nn : 0 ≤ C_w2 := by positivity
          gcongr
      _ = 2 * K ^ 2 + 2 * C_w2 * C_χ ^ 2 * A ^ 2 := by
          field_simp [hR_pos.ne']
          ring
  have hg_L6_bound : (eLpNorm g 6 volume).toReal ≤ C_w6 * (K + A) := by
    have hsqrt_le : Real.sqrt (∫ x : Space, gradSq g x) ≤
        Real.sqrt 2 * K + |C_χ| * Real.sqrt (2 * C_w2) * A := by
      have hsq_rhs : 2 * K ^ 2 + 2 * C_w2 * C_χ ^ 2 * A ^ 2 ≤
          (Real.sqrt 2 * K + |C_χ| * Real.sqrt (2 * C_w2) * A) ^ 2 := by
        have hCw2_nn : 0 ≤ 2 * C_w2 := by positivity
        have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsw : (Real.sqrt (2 * C_w2)) ^ 2 = 2 * C_w2 := Real.sq_sqrt hCw2_nn
        have hχsq : |C_χ| ^ 2 = C_χ ^ 2 := sq_abs C_χ
        have hcross : 0 ≤ 2 * (Real.sqrt 2 * K) * (|C_χ| * Real.sqrt (2 * C_w2) * A) := by
          positivity
        have hexp : (Real.sqrt 2 * K + |C_χ| * Real.sqrt (2 * C_w2) * A) ^ 2 =
            (Real.sqrt 2) ^ 2 * K ^ 2 + |C_χ| ^ 2 * (Real.sqrt (2 * C_w2)) ^ 2 * A ^ 2 +
              2 * (Real.sqrt 2 * K) * (|C_χ| * Real.sqrt (2 * C_w2) * A) := by ring
        rw [hexp, hs2, hsw, hχsq]
        linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * K + |C_χ| * Real.sqrt (2 * C_w2) * A)]
      exact Real.sqrt_le_sqrt (hgrad_g_int.trans hsq_rhs)
    calc (eLpNorm g 6 volume).toReal
        ≤ C_gns * Real.sqrt (∫ x : Space, gradSq g x) := hg_L6
      _ ≤ C_gns * (Real.sqrt 2 * K + |C_χ| * Real.sqrt (2 * C_w2) * A) :=
          mul_le_mul_of_nonneg_left hsqrt_le hCgns_pos.le
      _ ≤ C_w6 * (K + A) := by
          simp only [C_w6]
          have h1 : 0 ≤ C_gns * Real.sqrt 2 * A := by positivity
          have h2 : 0 ≤ C_gns * (|C_χ| * Real.sqrt (2 * C_w2)) * K := by positivity
          nlinarith
  let μ34 : Measure Space := volume.restrict (ball 0 (3 * R / 4))
  have hV_mem6 : MemLp (V s) 6 μ34 := by
    have hV_cont : ContinuousOn (V s) (closedBall 0 R) :=
      (smooth_slice_contDiffOn H.V_smooth hs_Icc).continuousOn.mono hclR_2R
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn hV_cont
    have : Fact (volume (ball (0 : Space) (3 * R / 4)) < ⊤) := ⟨measure_ball_lt_top⟩
    refine MemLp.of_bound
      ((hV_cont.mono (hB34_R.trans ball_subset_closedBall)).aestronglyMeasurable measurableSet_ball)
      M ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hM x (ball_subset_closedBall (hB34_R hx))
  have hU_mem6 : MemLp (U s) 6 μ34 := by
    have hU_cont : ContinuousOn (U s) (closedBall 0 R) :=
      (smooth_slice_contDiffOn H.sol.velocity hs_Icc).continuousOn.mono hclR_2R
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn hU_cont
    have : Fact (volume (ball (0 : Space) (3 * R / 4)) < ⊤) := ⟨measure_ball_lt_top⟩
    refine MemLp.of_bound
      ((hU_cont.mono (hB34_R.trans ball_subset_closedBall)).aestronglyMeasurable measurableSet_ball)
      M ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hM x (ball_subset_closedBall (hB34_R hx))
  have hb_mem6 : MemLp (b s) 6 μ34 := by
    have hb_cont : ContinuousOn (b s) (closedBall 0 R) :=
      (smooth_slice_contDiffOn H.b_smooth hs_Icc).continuousOn.mono hclR_2R
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn hb_cont
    have : Fact (volume (ball (0 : Space) (3 * R / 4)) < ⊤) := ⟨measure_ball_lt_top⟩
    refine MemLp.of_bound
      ((hb_cont.mono (hB34_R.trans ball_subset_closedBall)).aestronglyMeasurable measurableSet_ball)
      M ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hM x (ball_subset_closedBall (hB34_R hx))
  obtain ⟨he_mem6_R, he_L6_R⟩ := H.e_L6 s hs_Ioc
  have he_mem6 : MemLp (e s) 6 μ34 := he_mem6_R.mono_measure (Measure.restrict_mono hB34_R le_rfl)
  have hg_mem6_34 : MemLp g 6 μ34 := hg_mem6.mono_measure Measure.restrict_le_self
  have hV_eq_ge : V s =ᵐ[μ34] g + e s := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp [g, W_loc, H.χ_one x hx]
  have hV_L6_le : (eLpNorm (V s) 6 μ34).toReal ≤ (C_w6 + 2 * |C_e|) * (K + A) := by
    have htri : eLpNorm (V s) 6 μ34 ≤ eLpNorm g 6 volume + eLpNorm (e s) 6 (volume.restrict (ball 0 R)) := by
      rw [eLpNorm_congr_ae hV_eq_ge]
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
      · exact eLpNorm_mono_measure g Measure.restrict_le_self
      · exact eLpNorm_mono_measure (e s) (Measure.restrict_mono hB34_R le_rfl)
    have hfin : eLpNorm g 6 volume + eLpNorm (e s) 6 (volume.restrict (ball 0 R)) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hg_mem6.eLpNorm_ne_top, he_mem6_R.eLpNorm_ne_top⟩
    have htr := (ENNReal.toReal_le_toReal hV_mem6.eLpNorm_ne_top hfin).2 htri
    rw [ENNReal.toReal_add hg_mem6.eLpNorm_ne_top he_mem6_R.eLpNorm_ne_top] at htr
    have h1s : (1 + s) ^ (-(1 / 4 : ℝ)) ≤ 2 := by
      have hs8 : (1 / 8 : ℝ) ≤ 1 + s := by linarith [hs.1]
      have hpos : (0 : ℝ) < 1 + s := by linarith
      rw [Real.rpow_neg hpos.le]
      have hge : (1 / 2 : ℝ) ≤ (1 + s) ^ (1 / 4 : ℝ) := by
        have h16 : (1 / 16 : ℝ) ≤ 1 + s := by linarith
        have := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h24 : ((1 / 16 : ℝ) ^ (1 / 4 : ℝ)) = 1 / 2 := by
          rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) by norm_num,
            ← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        rwa [h24] at this
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hge
      norm_num at this
      exact this
    have he_le : (eLpNorm (e s) 6 (volume.restrict (ball 0 R))).toReal ≤ 2 * |C_e| * A := by
      have hCe_pos := H.hCe_pos
      have := he_L6_R.trans (mul_le_mul_of_nonneg_left h1s (by positivity : 0 ≤ C_e * A))
      rw [← hCe_abs]
      linarith
    calc (eLpNorm (V s) 6 μ34).toReal
        ≤ (eLpNorm g 6 volume).toReal +
            (eLpNorm (e s) 6 (volume.restrict (ball 0 R))).toReal := htr
      _ ≤ C_w6 * (K + A) + 2 * |C_e| * A := add_le_add hg_L6_bound he_le
      _ ≤ (C_w6 + 2 * |C_e|) * (K + A) := by nlinarith [abs_nonneg C_e, hK_nn]
  have hb_L6_le : (eLpNorm (b s) 6 μ34).toReal ≤
      2 * |C_b| * (4 * Real.pi / 3) ^ (1 / 6 : ℝ) * A := by
    let M_b : ℝ := 2 * C_b * (A / R)
    have hMb_nn : 0 ≤ M_b := by have := H.hCb_pos; positivity
    have hb_ae : ∀ᵐ x ∂μ34, ‖b s x‖ ≤ M_b := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact (H.b_pointwise_bounds hs_Icc (hB34_R hx)).1
    have hbound : eLpNorm (b s) 6 μ34 ≤
        (μ34 univ) ^ ((6 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal M_b :=
      eLpNorm_le_of_ae_bound hb_mem6.aestronglyMeasurable hb_ae
    have hvol_le : μ34 univ ≤ ENNReal.ofReal ((4 * Real.pi / 3) * R ^ 3) := by
      calc μ34 univ = volume (ball (0 : Space) (3 * R / 4)) := Measure.restrict_apply_univ _
        _ ≤ volume (ball (0 : Space) R) := measure_mono hB34_R
        _ = ENNReal.ofReal ((4 * Real.pi / 3) * R ^ 3) := by
            rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR_pos.le,
              ← ENNReal.ofReal_mul (pow_nonneg hR_pos.le 3)]
            ring_nf
    have hbound' : eLpNorm (b s) 6 μ34 ≤
        (ENNReal.ofReal ((4 * Real.pi / 3) * R ^ 3)) ^ (1 / 6 : ℝ) * ENNReal.ofReal M_b := by
      rw [show ((6 : ℝ≥0∞).toReal)⁻¹ = (1 / 6 : ℝ) by norm_num] at hbound
      have hrp_le : (μ34 univ) ^ (1 / 6 : ℝ) ≤
          (ENNReal.ofReal ((4 * Real.pi / 3) * R ^ 3)) ^ (1 / 6 : ℝ) :=
        ENNReal.rpow_le_rpow hvol_le (by norm_num)
      exact hbound.trans (by gcongr)
    have hfin : (ENNReal.ofReal ((4 * Real.pi / 3) * R ^ 3)) ^ (1 / 6 : ℝ) *
        ENNReal.ofReal M_b ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top
    have htr := (ENNReal.toReal_le_toReal hb_mem6.eLpNorm_ne_top hfin).2 hbound'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMb_nn,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _),
      Real.mul_rpow (by positivity) (pow_nonneg hR_pos.le 3),
      ← Real.rpow_natCast R 3, ← Real.rpow_mul hR_pos.le] at htr
    have h36 : ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 / 2 := by norm_num
    rw [h36] at htr
    have hR_half : R ^ (1 / 2 : ℝ) * (A / R) ≤ A := by
      have h1 : R ^ (1 / 2 : ℝ) ≤ R := by
        rw [← Real.sqrt_eq_rpow]
        have : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR_pos.le
        have hge1 : 1 ≤ Real.sqrt R := by
          rw [Real.le_sqrt zero_le_one hR_pos.le]; linarith [H.hR100]
        nlinarith
      calc R ^ (1 / 2 : ℝ) * (A / R)
          ≤ R * (A / R) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = A := mul_div_cancel₀ A hR_pos.ne'
    calc (eLpNorm (b s) 6 μ34).toReal
        ≤ (4 * Real.pi / 3) ^ (1 / 6 : ℝ) * R ^ (1 / 2 : ℝ) * (2 * C_b * (A / R)) := htr
      _ = 2 * |C_b| * (4 * Real.pi / 3) ^ (1 / 6 : ℝ) * (R ^ (1 / 2 : ℝ) * (A / R)) := by
          rw [← hCb_abs]; ring
      _ ≤ 2 * |C_b| * (4 * Real.pi / 3) ^ (1 / 6 : ℝ) * A :=
          mul_le_mul_of_nonneg_left hR_half (by positivity)
  have hV_L6_Cinit : (eLpNorm (V s) 6 μ34).toReal ≤ C_init * (K + A) := by
    refine hV_L6_le.trans (mul_le_mul_of_nonneg_right ?_ hKA_pos.le)
    simp only [C_init]
    have : 0 ≤ 2 * |C_b| * (4 * Real.pi / 3) ^ (1 / 6 : ℝ) := by positivity
    linarith
  have hU_L6_Cinit : (eLpNorm (U s) 6 μ34).toReal ≤ C_init * (K + A) := by
    have hU_eq : U s =ᵐ[μ34] V s - b s := by
      filter_upwards with x
      simp [H.V_def s x]
    have htri : eLpNorm (U s) 6 μ34 ≤ eLpNorm (V s) 6 μ34 + eLpNorm (b s) 6 μ34 := by
      rw [eLpNorm_congr_ae hU_eq, sub_eq_add_neg]
      calc eLpNorm (V s + -b s) 6 μ34
          ≤ eLpNorm (V s) 6 μ34 + eLpNorm (-b s) 6 μ34 :=
            eLpNorm_add_le (f := V s) (g := -b s) (μ := μ34) (by norm_num)
        _ = eLpNorm (V s) 6 μ34 + eLpNorm (b s) 6 μ34 := by rw [eLpNorm_neg]
    have hfin : eLpNorm (V s) 6 μ34 + eLpNorm (b s) 6 μ34 ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hV_mem6.eLpNorm_ne_top, hb_mem6.eLpNorm_ne_top⟩
    have htr := (ENNReal.toReal_le_toReal hU_mem6.eLpNorm_ne_top hfin).2 htri
    rw [ENNReal.toReal_add hV_mem6.eLpNorm_ne_top hb_mem6.eLpNorm_ne_top] at htr
    calc (eLpNorm (U s) 6 μ34).toReal
        ≤ (eLpNorm (V s) 6 μ34).toReal + (eLpNorm (b s) 6 μ34).toReal := htr
      _ ≤ (C_w6 + 2 * |C_e|) * (K + A) +
            2 * |C_b| * (4 * Real.pi / 3) ^ (1 / 6 : ℝ) * A :=
          add_le_add hV_L6_le hb_L6_le
      _ ≤ C_init * (K + A) := by
          simp only [C_init]
          have : 0 ≤ 2 * |C_b| * (4 * Real.pi / 3) ^ (1 / 6 : ℝ) * K := by positivity
          nlinarith
  refine ⟨?_, by linarith⟩
  have hpow6 := pow_le_pow_left₀ ENNReal.toReal_nonneg hV_L6_Cinit 6
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hV_mem6,
    show ((6 : ℝ≥0∞).toReal) = (6 : ℝ) by norm_num] at hpow6
  have hnn : 0 ≤ ∫ x, ‖V s x‖ ^ (6 : ℝ) ∂μ34 :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast _ 6,
    ← Real.rpow_mul hnn] at hpow6
  norm_num at hpow6
  exact hpow6

set_option maxHeartbeats 800000 in
/-- Short-time local energy inequality on `B_r(y)` (Section 6):
testing the corrected equation (6.2) with `V` times `localCutoff y r` (supported in `B_{2r}(y)`
and equal to `1` on `B_r(y)`) controls the supremum kinetic energy on `[s, s+h]` and the space-time
Dirichlet integral on `[s, s+h] × B_r(y)` by `C ((K+A)² r² + (A² + A³) h / r + A³ h)`. -/
lemma exists_short_time_local_energy (C_cz : ℝ≥0) (C_b C_e C_χ : ℝ) :
    ∃ C_ste : ℝ, 0 < C_ste ∧
      ∀ {T : Fin 3 → Fin 3 → (Space → ℝ) → (Space → ℝ)} {C_en A R : ℝ}
        {U : Velocity} {P P₀ : Pressure} {b V e w : Velocity} {χ : Space → ℝ}
        (H : LocalRescaledSetup T C_b C_e C_χ C_en A R U P P₀ b V e w χ)
        (hcz : ∀ (i j : Fin 3) (f : Space → ℝ),
          MemLp f (3 / 2 : ℝ≥0∞) volume →
          AEStronglyMeasurable (T i j f) volume ∧
          eLpNorm (T i j f) (3 / 2 : ℝ≥0∞) volume ≤ C_cz * eLpNorm f (3 / 2 : ℝ≥0∞) volume)
        {s K h r : ℝ} {y : Space}
        (hs : s ∈ Icc (-7 / 8 : ℝ) 0) (hK_nn : 0 ≤ K)
        (hgrad_K : (∫ x : Space, (χ x) ^ 2 * gradSq (w s) x) ≤ K ^ 2)
        (hh_pos : 0 < h) (hsh : s + h ≤ 0)
        (hy : y ∈ ball (0 : Space) (R / 2))
        (hr_pos : 0 < r) (hr_le : r ≤ 2),
        (∀ σ ∈ Icc s (s + h),
          (∫ x in ball y r, ‖V σ x‖ ^ 2) ≤
            C_ste * ((K + A) ^ 2 * r ^ 2 + (A ^ 2 + A ^ 3) * h / r + A ^ 3 * h)) ∧
        (∫ t in Icc s (s + h), ∫ x in ball y r, gradSq (V t) x) ≤
          C_ste * ((K + A) ^ 2 * r ^ 2 + (A ^ 2 + A ^ 3) * h / r + A ^ 3 * h) := by
  obtain ⟨C_init, hCinit_pos, hInit⟩ := exists_initial_slice_L6_bound C_b C_e C_χ
  obtain ⟨C_cut1, C_cut2, hCcut1_pos, hCcut2_pos, hCut⟩ := exists_localCutoff_bounds
  let C_V3 : ℝ := 4 + 32 * (4 * Real.pi / 3) * |C_b| ^ 3
  let C_P32 : ℝ := (9 * (C_cz : ℝ) + 1) ^ (3 / 2 : ℝ)
  let C_vol2 : ℝ := 8 * (4 * Real.pi / 3)
  let C_s : ℝ := (1 + C_vol2) * C_init ^ 2
  let C_lap : ℝ := C_cut2 * (2 * C_V3 + C_vol2)
  let C_conv1 : ℝ := C_cut1 * (C_V3 + 1)
  let C_conv2 : ℝ := 2 * |C_b| * (C_V3 + 1 + 8 * C_vol2)
  let C_press : ℝ := 2 * C_cut1 * (C_P32 + C_V3)
  let C_rate : ℝ := C_lap + C_conv1 + C_press + C_conv2 + 1
  let C_ste : ℝ := 2 * (C_s + C_rate + 1)
  refine ⟨C_ste, by positivity, ?_⟩
  intro T C_en A R U P P₀ b V e w χ H hcz s K h r y hs hK_nn hgrad_K hh_pos hsh hy hr_pos hr_le
  have hR_pos : 0 < R := by linarith [H.hR100]
  have hA_pos : 0 < A := by linarith [H.hA]
  have hKA_pos : 0 < K + A := by linarith
  have hCb_abs : C_b = |C_b| := (abs_of_pos H.hCb_pos).symm
  have hB2r_34 : ball y (2 * r) ⊆ ball (0 : Space) (3 * R / 4) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff] at hy ⊢
    have htri : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by
      simpa using norm_add_le y (z - y)
    linarith [H.hR100]
  have hB34_R : ball (0 : Space) (3 * R / 4) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hB2r_R : ball y (2 * r) ⊆ ball (0 : Space) R := hB2r_34.trans hB34_R
  have hBR_2R : ball (0 : Space) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  have hclR_2R : closedBall (0 : Space) R ⊆ ball 0 (2 * R) := closedBall_subset_ball (by linarith)
  let φ : Space → ℝ := localCutoff y r
  have hφ_cd : ContDiff ℝ ∞ φ := localCutoff_contDiff y r
  have hφ_cs : HasCompactSupport φ := localCutoff_hasCompactSupport hr_pos
  have hφ_sub2r : tsupport φ ⊆ ball y (2 * r) := localCutoff_tsupport_subset hr_pos
  have hφ_subR : tsupport φ ⊆ ball (0 : Space) R := hφ_sub2r.trans hB2r_R
  have hφ_sub2R : tsupport φ ⊆ ball (0 : Space) (2 * R) := hφ_subR.trans hBR_2R
  have hφ2_cs : HasCompactSupport (fun x => (φ x) ^ 2) := hφ_cs.mul_left
  have hφ2_subR : tsupport (fun x => (φ x) ^ 2) ⊆ ball (0 : Space) R := by
    refine (closure_mono ?_).trans hφ_subR
    intro z hz; rw [Function.mem_support] at hz ⊢; exact fun h0 => hz (by simp [h0])
  have hφ2_sub2R : tsupport (fun x => (φ x) ^ 2) ⊆ ball (0 : Space) (2 * R) :=
    hφ2_subR.trans hBR_2R
  -- Initial energy bound at `s`
  have hInit_V6 : (∫ x in ball 0 (3 * R / 4), ‖V s x‖ ^ 6) ≤ (C_init * (K + A)) ^ 6 :=
    (hInit H hs hK_nn hgrad_K).1
  have hInit_φV2 : (∫ x : Space, (φ x) ^ 2 * ‖V s x‖ ^ 2) ≤ C_s * (K + A) ^ 2 * r ^ 2 := by
    have hs_Icc : s ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hs.1], hs.2⟩
    have hVs_cont : ContinuousOn (fun x => ‖V s x‖ ^ 2) (ball 0 R) :=
      (((smooth_slice_contDiffOn H.V_smooth hs_Icc).continuousOn.mono hBR_2R).norm).pow 2
    have hint_φVs : Integrable (fun x => (φ x) ^ 2 * ‖V s x‖ ^ 2) volume :=
      integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR hVs_cont
    have hVs_int2_2r : IntegrableOn (fun x => ‖V s x‖ ^ 2) (ball y (2 * r)) volume := by
      have hcl : ContinuousOn (fun x => ‖V s x‖ ^ 2) (closedBall 0 R) :=
        (((smooth_slice_contDiffOn H.V_smooth hs_Icc).continuousOn.mono hclR_2R).norm).pow 2
      exact ((hcl.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall).mono_set hB2r_R
    have hVs_int6_34 : IntegrableOn (fun x => ‖V s x‖ ^ 6) (ball 0 (3 * R / 4)) volume := by
      have hcl : ContinuousOn (fun x => ‖V s x‖ ^ 6) (closedBall 0 R) :=
        (((smooth_slice_contDiffOn H.V_smooth hs_Icc).continuousOn.mono hclR_2R).norm).pow 6
      exact ((hcl.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall).mono_set hB34_R
    have hVs_int6_2r : IntegrableOn (fun x => ‖V s x‖ ^ 6) (ball y (2 * r)) volume :=
      hVs_int6_34.mono_set hB2r_34
    have hle_2r : (∫ x : Space, (φ x) ^ 2 * ‖V s x‖ ^ 2) ≤ ∫ x in ball y (2 * r), ‖V s x‖ ^ 2 := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono hint_φVs ((integrable_indicator_iff measurableSet_ball).2 hVs_int2_2r)
        fun x => ?_
      by_cases hx : x ∈ ball y (2 * r)
      · simp only [indicator_of_mem hx]
        have h01 : (φ x) ^ 2 ≤ 1 := by
          nlinarith [localCutoff_nonneg y r x, localCutoff_le_one y r x]
        nlinarith [sq_nonneg ‖V s x‖]
      · have hnot : x ∉ tsupport φ := fun h => hx (hφ_sub2r h)
        simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hnot]
    let M6 : ℝ := C_init * (K + A)
    have hM6_pos : 0 < M6 := mul_pos hCinit_pos hKA_pos
    let S6 : ℝ := M6 / Real.sqrt r
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.2 hr_pos
    have hS6_pos : 0 < S6 := div_pos hM6_pos hsr_pos
    have hconst_int : IntegrableOn (fun _ : Space => M6 ^ 2 / r) (ball y (2 * r)) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hpw_6 : ∀ x ∈ ball y (2 * r),
        ‖V s x‖ ^ 2 ≤ (r ^ 2 / M6 ^ 4) * ‖V s x‖ ^ 6 + M6 ^ 2 / r := by
      intro x _
      have hu := sq_le_pow_six_add_one (div_nonneg (norm_nonneg (V s x)) hS6_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hu (sq_nonneg S6)
      have hsr2 : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr_pos.le
      have hsr6 : (Real.sqrt r) ^ 6 = r ^ 3 := by
        have : (Real.sqrt r) ^ 6 = ((Real.sqrt r) ^ 2) ^ 3 := by ring
        rw [this, hsr2]
      have hEq1 : S6 ^ 2 * (‖V s x‖ / S6) ^ 2 = ‖V s x‖ ^ 2 := by field_simp [hS6_pos.ne']
      have hEq2 : S6 ^ 2 * ((‖V s x‖ / S6) ^ 6 + 1) =
          (r ^ 2 / M6 ^ 4) * ‖V s x‖ ^ 6 + M6 ^ 2 / r := by
        simp only [S6]
        field_simp [hM6_pos.ne', hsr_pos.ne', hr_pos.ne']
        rw [hsr6, hsr2]
        ring
      linarith
    have h6_2r_le : (∫ x in ball y (2 * r), ‖V s x‖ ^ 6) ≤ M6 ^ 6 :=
      (setIntegral_mono_set hVs_int6_34
        (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) 6)
        (Eventually.of_forall hB2r_34)).trans hInit_V6
    have hrhs6_int : IntegrableOn (fun x => (r ^ 2 / M6 ^ 4) * ‖V s x‖ ^ 6 + M6 ^ 2 / r)
        (ball y (2 * r)) volume := (hVs_int6_2r.const_mul _).add hconst_int
    calc (∫ x : Space, (φ x) ^ 2 * ‖V s x‖ ^ 2)
        ≤ ∫ x in ball y (2 * r), ‖V s x‖ ^ 2 := hle_2r
      _ ≤ ∫ x in ball y (2 * r), ((r ^ 2 / M6 ^ 4) * ‖V s x‖ ^ 6 + M6 ^ 2 / r) :=
          setIntegral_mono_on hVs_int2_2r hrhs6_int measurableSet_ball hpw_6
      _ = (r ^ 2 / M6 ^ 4) * (∫ x in ball y (2 * r), ‖V s x‖ ^ 6) +
            volume.real (ball y (2 * r)) * (M6 ^ 2 / r) := by
          rw [integral_add (hVs_int6_2r.const_mul _) hconst_int, integral_const_mul,
            setIntegral_const, smul_eq_mul]
      _ ≤ (r ^ 2 / M6 ^ 4) * M6 ^ 6 + ((4 * Real.pi / 3) * (2 * r) ^ 3) * (M6 ^ 2 / r) := by
          rw [volume_real_ball y (by positivity)]
          gcongr
      _ = C_s * (K + A) ^ 2 * r ^ 2 := by
          simp only [C_s, C_vol2, M6]
          field_simp [hM6_pos.ne', hr_pos.ne']
          ring
  -- Space-time PDE RHS paired with `φ² V` (kept opaque as `rhs_pt` to prevent deep unfolding)
  let F_vec : ℝ → Space → Space :=
    fun t x => lap (V t) x - fderiv ℝ (U t) x (U t x) - grad (P₀ t) x
  obtain ⟨rhs_pt, hrhs_def⟩ : ∃ rhs_pt : ℝ → Space → ℝ,
      ∀ t x, rhs_pt t x = (φ x) ^ 2 * inner ℝ (F_vec t x) (V t x) :=
    ⟨fun t x => (φ x) ^ 2 * inner ℝ (F_vec t x) (V t x), fun _ _ => rfl⟩
  have hF_cont_dom : ContinuousOn (Function.uncurry F_vec)
      (Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) (2 * R)) := by
    let S_dom : Set (ℝ × Space) := Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) (2 * R)
    have hlap_cont : ContinuousOn (fun p : ℝ × Space => lap (V p.1) p.2) S_dom := by
      simp only [lap]
      refine continuousOn_fin3_sum_vec fun i => ?_
      exact (smooth_dx (by norm_num) isOpen_ball
        (smooth_dx (by norm_num) isOpen_ball H.V_smooth i) i).continuousOn
    have hconv_cont : ContinuousOn (fun p : ℝ × Space => fderiv ℝ (U p.1) p.2 (U p.1 p.2)) S_dom := by
      have heq : (fun p : ℝ × Space => fderiv ℝ (U p.1) p.2 (U p.1 p.2)) =
          fun p : ℝ × Space => ∑ i : Fin 3, (Function.uncurry U p i) • dx (U p.1) i p.2 := by
        ext p j; rw [fderiv_apply_eq_sum_dx]; rfl
      rw [heq]
      refine continuousOn_fin3_sum_vec fun i => ?_
      let pi : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      exact (pi.continuous.comp_continuousOn H.sol.velocity.continuousOn).smul
        (smooth_dx (by norm_num) isOpen_ball H.sol.velocity i).continuousOn
    have hgrad_cont : ContinuousOn (fun p : ℝ × Space => grad (P₀ p.1) p.2) S_dom := by
      have heq : (fun p : ℝ × Space => grad (P₀ p.1) p.2) =
          fun p : ℝ × Space => ∑ i : Fin 3, dx (P₀ p.1) i p.2 • direction i := by
        ext p j
        simp [grad, Fin.sum_univ_three, direction_apply]
        fin_cases j <;> simp
      rw [heq]
      refine continuousOn_fin3_sum_vec fun i => ?_
      exact (smooth_dx (by norm_num) isOpen_ball H.P₀_smooth i).continuousOn.smul continuousOn_const
    exact (hlap_cont.sub hconv_cont).sub hgrad_cont
  have hrhs_cont : ContinuousOn (Function.uncurry rhs_pt) (Icc (-1 : ℝ) 0 ×ˢ univ) := by
    have hrhs_unc : Function.uncurry rhs_pt =
        fun p : ℝ × Space => (φ p.2) ^ 2 * inner ℝ (F_vec p.1 p.2) (V p.1 p.2) := by
      ext ⟨τ, z⟩; exact hrhs_def τ z
    rw [hrhs_unc]
    let S_dom : Set (ℝ × Space) := Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) (2 * R)
    have hloc : ContinuousOn (fun p : ℝ × Space => inner ℝ (F_vec p.1 p.2) (V p.1 p.2)) S_dom :=
      ContinuousOn.inner hF_cont_dom H.V_smooth.continuousOn
    rintro ⟨t, x⟩ ⟨ht, _⟩
    by_cases hx : x ∈ ball (0 : Space) (2 * R)
    · have h1 : ContinuousWithinAt (fun p : ℝ × Space => (φ p.2) ^ 2)
          (Icc (-1 : ℝ) 0 ×ˢ univ) (t, x) :=
        ((hφ_cd.continuous.pow 2).comp continuous_snd).continuousWithinAt
      have h2_dom : ContinuousWithinAt (fun p : ℝ × Space => inner ℝ (F_vec p.1 p.2) (V p.1 p.2))
          S_dom (t, x) := hloc (t, x) ⟨ht, hx⟩
      have h2 : ContinuousWithinAt (fun p : ℝ × Space => inner ℝ (F_vec p.1 p.2) (V p.1 p.2))
          (Icc (-1 : ℝ) 0 ×ˢ univ) (t, x) := by
        rw [ContinuousWithinAt] at h2_dom ⊢
        have hnhds_within : S_dom ∈ 𝓝[Icc (-1 : ℝ) 0 ×ˢ univ] (t, x) := by
          rw [mem_nhdsWithin]
          refine ⟨univ ×ˢ ball (0 : Space) (2 * R), isOpen_univ.prod isOpen_ball, ⟨trivial, hx⟩, ?_⟩
          rintro ⟨τ, z⟩ ⟨⟨_, hz⟩, ⟨hτ, _⟩⟩
          exact ⟨hτ, hz⟩
        exact h2_dom.mono_left (nhdsWithin_le_iff.2 hnhds_within)
      exact h1.mul h2
    · have hnot : x ∉ tsupport φ := fun h => hx (hφ_sub2R h)
      have heq : (fun p : ℝ × Space => (φ p.2) ^ 2 * inner ℝ (F_vec p.1 p.2) (V p.1 p.2)) =ᶠ[𝓝 (t, x)] 0 := by
        have hopen : IsOpen ((univ : Set ℝ) ×ˢ (tsupport φ)ᶜ) :=
          isOpen_univ.prod (isClosed_tsupport φ).isOpen_compl
        filter_upwards [hopen.mem_nhds ⟨trivial, hnot⟩] with ⟨τ, z⟩ ⟨_, hz⟩
        have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp only [hz0, sq, zero_mul, Pi.zero_apply]
      have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact continuousWithinAt_const.congr_of_eventuallyEq
        (heq.filter_mono nhdsWithin_le_nhds) (by simp only [hx0, sq, zero_mul, Pi.zero_apply]; rfl)
  -- Pointwise-in-time spatial energy identity + estimate for `t ∈ Icc (-1) 0`
  have hspatial_bound : ∀ t ∈ Icc (-1 : ℝ) 0,
      (∫ x : Space, rhs_pt t x) + (∫ x : Space, (φ x) ^ 2 * gradSq (V t) x) ≤
        C_rate * ((A ^ 2 + A ^ 3) / r + A ^ 3) := by
    intro t ht
    have hVt_cd : ContDiffOn ℝ ∞ (V t) (ball 0 R) :=
      (smooth_slice_contDiffOn H.V_smooth ht).mono hBR_2R
    have hUt_cd : ContDiffOn ℝ ∞ (U t) (ball 0 R) :=
      (smooth_slice_contDiffOn H.sol.velocity ht).mono hBR_2R
    have hbt_cd : ContDiffOn ℝ ∞ (b t) (ball 0 R) :=
      (smooth_slice_contDiffOn H.b_smooth ht).mono hBR_2R
    have hPt_cd : ContDiffOn ℝ ∞ (P₀ t) (ball 0 R) :=
      (smooth_slice_contDiffOn H.P₀_smooth ht).mono hBR_2R
    have hlap_ibp := ibp_lap_cutoff isOpen_ball hφ_cd hφ_cs hφ_subR
      (hVt_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ _))
    have hgrad_ibp := ibp_grad_cutoff isOpen_ball hφ_cd hφ_cs hφ_subR
      (hPt_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _))
      (hVt_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _))
      (fun x hx => H.V_solenoidal ht hx)
    have hconv_ibp := ibp_convection_cutoff isOpen_ball hφ_cd hφ_cs hφ_subR
      (hUt_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _))
      (hVt_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _))
      (fun x hx => H.sol.solenoidal t ht x (hBR_2R hx))
    have hi_lap : Integrable (fun x => inner ℝ (lap (V t) x) ((φ x) ^ 2 • V t x)) volume := by
      have hloc : ContinuousOn (fun x => inner ℝ (lap (V t) x) (V t x)) (ball 0 R) := by
        have hl : ContinuousOn (lap (V t)) (ball 0 R) :=
          (continuousOn_fin3_sum_vec fun i =>
            (smooth_slice_contDiffOn (smooth_dx (by norm_num) isOpen_ball
              (smooth_dx (by norm_num) isOpen_ball H.V_smooth i) i) ht).continuousOn).mono hBR_2R
        exact ContinuousOn.inner hl hVt_cd.continuousOn
      exact (integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR hloc).congr
        (Eventually.of_forall fun x => by simp [inner_smul_right])
    have hi_convU : Integrable (fun x => inner ℝ (fderiv ℝ (U t) x (U t x)) ((φ x) ^ 2 • V t x))
        volume := by
      have hloc : ContinuousOn (fun x => inner ℝ (fderiv ℝ (U t) x (U t x)) (V t x)) (ball 0 R) := by
        have hc : ContinuousOn (fun x => fderiv ℝ (U t) x (U t x)) (ball 0 R) :=
          ((hUt_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuousOn_fderiv_of_isOpen
            isOpen_ball le_rfl).clm_apply hUt_cd.continuousOn
        exact ContinuousOn.inner hc hVt_cd.continuousOn
      exact (integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR hloc).congr
        (Eventually.of_forall fun x => by simp [inner_smul_right])
    have hi_convV : Integrable (fun x => inner ℝ (fderiv ℝ (V t) x (U t x)) ((φ x) ^ 2 • V t x))
        volume := by
      have hloc : ContinuousOn (fun x => inner ℝ (fderiv ℝ (V t) x (U t x)) (V t x)) (ball 0 R) := by
        have hc : ContinuousOn (fun x => fderiv ℝ (V t) x (U t x)) (ball 0 R) :=
          ((hVt_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuousOn_fderiv_of_isOpen
            isOpen_ball le_rfl).clm_apply hUt_cd.continuousOn
        exact ContinuousOn.inner hc hVt_cd.continuousOn
      exact (integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR hloc).congr
        (Eventually.of_forall fun x => by simp [inner_smul_right])
    have hi_convb : Integrable (fun x => inner ℝ (fderiv ℝ (b t) x (U t x)) ((φ x) ^ 2 • V t x))
        volume := by
      have hloc : ContinuousOn (fun x => inner ℝ (fderiv ℝ (b t) x (U t x)) (V t x)) (ball 0 R) := by
        have hc : ContinuousOn (fun x => fderiv ℝ (b t) x (U t x)) (ball 0 R) :=
          ((hbt_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuousOn_fderiv_of_isOpen
            isOpen_ball le_rfl).clm_apply hUt_cd.continuousOn
        exact ContinuousOn.inner hc hVt_cd.continuousOn
      exact (integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR hloc).congr
        (Eventually.of_forall fun x => by simp [inner_smul_right])
    have hi_grad : Integrable (fun x => inner ℝ (grad (P₀ t) x) ((φ x) ^ 2 • V t x)) volume := by
      have hloc : ContinuousOn (fun x => inner ℝ (grad (P₀ t) x) (V t x)) (ball 0 R) := by
        have hg : ContinuousOn (grad (P₀ t)) (ball 0 R) := by
          have heq : grad (P₀ t) = fun x => ∑ i : Fin 3, dx (P₀ t) i x • direction i := by
            ext x j; simp [grad, Fin.sum_univ_three, direction_apply]; fin_cases j <;> simp
          rw [heq]
          refine continuousOn_fin3_sum_vec fun i => ?_
          exact ((smooth_slice_contDiffOn (smooth_dx (by norm_num) isOpen_ball H.P₀_smooth i)
            ht).continuousOn.mono hBR_2R).smul continuousOn_const
        exact ContinuousOn.inner hg hVt_cd.continuousOn
      exact (integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR hloc).congr
        (Eventually.of_forall fun x => by simp [inner_smul_right])
    have hrhs_split : (∫ x : Space, rhs_pt t x) =
        (∫ x : Space, inner ℝ (lap (V t) x) ((φ x) ^ 2 • V t x)) -
        (∫ x : Space, inner ℝ (fderiv ℝ (V t) x (U t x)) ((φ x) ^ 2 • V t x)) +
        (∫ x : Space, inner ℝ (fderiv ℝ (b t) x (U t x)) ((φ x) ^ 2 • V t x)) -
        (∫ x : Space, inner ℝ (grad (P₀ t) x) ((φ x) ^ 2 • V t x)) := by
      have hU_split : (∫ x : Space, inner ℝ (fderiv ℝ (U t) x (U t x)) ((φ x) ^ 2 • V t x)) =
          (∫ x : Space, inner ℝ (fderiv ℝ (V t) x (U t x)) ((φ x) ^ 2 • V t x)) -
          (∫ x : Space, inner ℝ (fderiv ℝ (b t) x (U t x)) ((φ x) ^ 2 • V t x)) := by
        rw [← integral_sub hi_convV hi_convb]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        by_cases hx : x ∈ ball (0 : Space) R
        · have hdU : DifferentiableAt ℝ (U t) x :=
            (hUt_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
          have hdb : DifferentiableAt ℝ (b t) x :=
            (hbt_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
          have hVeq : V t = U t + b t := by ext w j; simp [H.V_def t w]
          have hfdV : fderiv ℝ (V t) x = fderiv ℝ (U t) x + fderiv ℝ (b t) x := by
            rw [hVeq]
            exact (hdU.hasFDerivAt.add hdb.hasFDerivAt).fderiv
          rw [hfdV]
          change inner ℝ (fderiv ℝ (U t) x (U t x)) ((φ x) ^ 2 • V t x) =
            inner ℝ (fderiv ℝ (U t) x (U t x) + fderiv ℝ (b t) x (U t x)) ((φ x) ^ 2 • V t x) -
              inner ℝ (fderiv ℝ (b t) x (U t x)) ((φ x) ^ 2 • V t x)
          rw [inner_add_left]
          ring
        · have hnot : x ∉ tsupport φ := fun h => hx (hφ_subR h)
          have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
          simp only [hφ0, sq, zero_mul, zero_smul, inner_zero_right, sub_self]
      have hpw_rhs : ∀ x : Space, rhs_pt t x =
          inner ℝ (lap (V t) x) ((φ x) ^ 2 • V t x) -
          inner ℝ (fderiv ℝ (U t) x (U t x)) ((φ x) ^ 2 • V t x) -
          inner ℝ (grad (P₀ t) x) ((φ x) ^ 2 • V t x) := by
        intro x
        rw [hrhs_def t x]
        simp only [F_vec, inner_sub_left, inner_smul_right]
        ring
      simp_rw [hpw_rhs]
      have hi12 : Integrable (fun x => inner ℝ (lap (V t) x) ((φ x) ^ 2 • V t x) -
          inner ℝ (fderiv ℝ (U t) x (U t x)) ((φ x) ^ 2 • V t x)) volume :=
        hi_lap.sub hi_convU
      rw [integral_sub hi12 hi_grad, integral_sub hi_lap hi_convU, hU_split]
      ring
    rw [hrhs_split, hlap_ibp, hconv_ibp, hgrad_ibp]
    -- Bound each of the four spatial integrals on `ball y (2 * r) ⊆ ball 0 R`
    obtain ⟨hV_int3, hV_le3⟩ := H.V_cubeMass_ball_R ht
    have hV_le3' : (∫ x in ball 0 R, ‖V t x‖ ^ 3) ≤ C_V3 * A ^ 3 := by
      simpa [C_V3, ← hCb_abs] using hV_le3
    have hU_int3 : IntegrableOn (fun x => ‖U t x‖ ^ 3) (ball 0 R) volume :=
      (H.crit t ht).1.mono_set hBR_2R
    have hU_le3 : (∫ x in ball 0 R, ‖U t x‖ ^ 3) ≤ A ^ 3 :=
      (setIntegral_mono_set (H.crit t ht).1
        (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) 3)
        (Eventually.of_forall hBR_2R)).trans (H.crit t ht).2
    have hP_le32 : (∫ x in ball 0 R, |P₀ t x| ^ (3 / 2 : ℝ)) ≤ C_P32 * A ^ 3 :=
      H.P₀_L32_ball_R hcz ht
    have hP_int32 : IntegrableOn (fun x => |P₀ t x| ^ (3 / 2 : ℝ)) (ball 0 R) volume := by
      have hcl : ContinuousOn (fun x => |P₀ t x| ^ (3 / 2 : ℝ)) (closedBall 0 R) :=
        (((smooth_slice_contDiffOn H.P₀_smooth ht).continuousOn.mono hclR_2R).abs).rpow_const
          (fun _ _ => Or.inr (by norm_num))
      exact (hcl.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    -- Term 1: `(1/2) ∫ lap(φ²) ‖V t‖² ≤ C_lap * A² / r`
    have hT1 : (1 / 2 : ℝ) * (∫ x : Space, lap (fun z => (φ z) ^ 2) x * ‖V t x‖ ^ 2) ≤
        C_lap * (A ^ 2 / r) := by
      have hlap_cs : HasCompactSupport (lap (fun z => (φ z) ^ 2)) := by
        refine HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact ?_
        intro x hx; rw [Function.mem_support] at hx
        by_contra hnot
        have heq : (fun z => (φ z) ^ 2) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
        have hdx0 : ∀ i : Fin 3, dx (fun z => (φ z) ^ 2) i =ᶠ[𝓝 x] 0 := by
          intro i; filter_upwards [heq.fderiv (𝕜 := ℝ)] with z hz; simp [dx, hz]
        exact hx (Finset.sum_eq_zero fun i _ => by simp [dx, (hdx0 i).fderiv_eq])
      have hlap_sub2r' : tsupport (lap (fun z => (φ z) ^ 2)) ⊆ ball y (2 * r) := by
        refine (closure_minimal ?_ (isClosed_tsupport φ)).trans hφ_sub2r
        intro x hx; rw [Function.mem_support] at hx
        by_contra hnot
        have heq : (fun z => (φ z) ^ 2) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
        have hdx0 : ∀ i : Fin 3, dx (fun z => (φ z) ^ 2) i =ᶠ[𝓝 x] 0 := by
          intro i; filter_upwards [heq.fderiv (𝕜 := ℝ)] with z hz; simp [dx, hz]
        exact hx (Finset.sum_eq_zero fun i _ => by simp [dx, (hdx0 i).fderiv_eq])
      have hlap_cont : Continuous (lap (fun z => (φ z) ^ 2)) := by
        refine continuous_fin3_sum fun i => ?_
        have hdi : ContDiff ℝ ∞ (dx (fun z => (φ z) ^ 2) i) := by
          show ContDiff ℝ ∞ (fun x => fderiv ℝ (fun z => (φ z) ^ 2) x (direction i))
          exact (((hφ_cd.pow 2).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
        show Continuous (fun x => fderiv ℝ (dx (fun z => (φ z) ^ 2) i) x (direction i))
        exact (hdi.continuous_fderiv (by simp)).clm_apply continuous_const
      have hint1 : Integrable (fun x => lap (fun z => (φ z) ^ 2) x * ‖V t x‖ ^ 2) volume :=
        integrable_cutoff_mul_on isOpen_ball hlap_cont hlap_cs (hlap_sub2r'.trans hB2r_R)
          ((hVt_cd.continuousOn.norm).pow 2)
      have hVt_int2_2r : IntegrableOn (fun x => ‖V t x‖ ^ 2) (ball y (2 * r)) volume := by
        have hcl : ContinuousOn (fun x => ‖V t x‖ ^ 2) (closedBall 0 R) :=
          (((smooth_slice_contDiffOn H.V_smooth ht).continuousOn.mono hclR_2R).norm).pow 2
        exact ((hcl.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
          ball_subset_closedBall).mono_set hB2r_R
      have hVt_int3_2r : IntegrableOn (fun x => ‖V t x‖ ^ 3) (ball y (2 * r)) volume :=
        hV_int3.mono_set hB2r_R
      have hle1 : (∫ x : Space, lap (fun z => (φ z) ^ 2) x * ‖V t x‖ ^ 2) ≤
          (C_cut2 / r ^ 2) * ∫ x in ball y (2 * r), ‖V t x‖ ^ 2 := by
        rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
        refine integral_mono hint1
          (((integrable_indicator_iff measurableSet_ball).2 hVt_int2_2r).const_mul _) fun x => ?_
        by_cases hx : x ∈ ball y (2 * r)
        · simp only [indicator_of_mem hx]
          have hcut := (hCut y r hr_pos x).2
          calc lap (fun z => (φ z) ^ 2) x * ‖V t x‖ ^ 2
              ≤ |lap (fun z => (φ z) ^ 2) x| * ‖V t x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
            _ ≤ (C_cut2 / r ^ 2) * ‖V t x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hcut (sq_nonneg _)
        · have hnot : x ∉ tsupport (lap (fun z => (φ z) ^ 2)) := fun h => hx (hlap_sub2r' h)
          have h0 : lap (fun z => (φ z) ^ 2) x = 0 := image_eq_zero_of_notMem_tsupport hnot
          simp only [indicator_of_notMem hx, not_false_eq_true, h0, zero_mul, mul_zero, le_rfl]
      let Sr : ℝ := A / r
      have hSr_pos : 0 < Sr := div_pos hA_pos hr_pos
      have hconst_int : IntegrableOn (fun _ : Space => A ^ 2 / r ^ 2) (ball y (2 * r)) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hpw_V2 : ∀ x ∈ ball y (2 * r),
          ‖V t x‖ ^ 2 ≤ (r / A) * ‖V t x‖ ^ 3 + A ^ 2 / r ^ 2 := by
        intro x _
        have hu := sq_le_cube_add_one (div_nonneg (norm_nonneg (V t x)) hSr_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hu (sq_nonneg Sr)
        have hEq1 : Sr ^ 2 * (‖V t x‖ / Sr) ^ 2 = ‖V t x‖ ^ 2 := by field_simp [hSr_pos.ne']
        have hEq2 : Sr ^ 2 * ((‖V t x‖ / Sr) ^ 3 + 1) =
            (r / A) * ‖V t x‖ ^ 3 + A ^ 2 / r ^ 2 := by
          simp only [Sr]; field_simp [hA_pos.ne', hr_pos.ne']
        linarith
      have hV2_le : (∫ x in ball y (2 * r), ‖V t x‖ ^ 2) ≤
          (C_V3 + C_vol2) * r * A ^ 2 := by
        have h3_2r : (∫ x in ball y (2 * r), ‖V t x‖ ^ 3) ≤ C_V3 * A ^ 3 :=
          (setIntegral_mono_set hV_int3
            (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) 3)
            (Eventually.of_forall hB2r_R)).trans hV_le3'
        have hrhsV_int : IntegrableOn (fun x => (r / A) * ‖V t x‖ ^ 3 + A ^ 2 / r ^ 2)
            (ball y (2 * r)) volume := (hVt_int3_2r.const_mul _).add hconst_int
        calc (∫ x in ball y (2 * r), ‖V t x‖ ^ 2)
            ≤ ∫ x in ball y (2 * r), ((r / A) * ‖V t x‖ ^ 3 + A ^ 2 / r ^ 2) :=
              setIntegral_mono_on hVt_int2_2r hrhsV_int measurableSet_ball hpw_V2
          _ = (r / A) * (∫ x in ball y (2 * r), ‖V t x‖ ^ 3) +
                volume.real (ball y (2 * r)) * (A ^ 2 / r ^ 2) := by
              rw [integral_add (hVt_int3_2r.const_mul _) hconst_int, integral_const_mul,
                setIntegral_const, smul_eq_mul]
          _ ≤ (r / A) * (C_V3 * A ^ 3) + ((4 * Real.pi / 3) * (2 * r) ^ 3) * (A ^ 2 / r ^ 2) := by
              rw [volume_real_ball y (by positivity)]
              gcongr
          _ = (C_V3 + C_vol2) * r * A ^ 2 := by
              simp only [C_vol2]
              field_simp [hA_pos.ne', hr_pos.ne']
              ring
      calc (1 / 2 : ℝ) * (∫ x : Space, lap (fun z => (φ z) ^ 2) x * ‖V t x‖ ^ 2)
          ≤ (1 / 2 : ℝ) * ((C_cut2 / r ^ 2) * ((C_V3 + C_vol2) * r * A ^ 2)) := by
            gcongr
            exact hle1.trans (mul_le_mul_of_nonneg_left hV2_le (by positivity))
        _ ≤ C_lap * (A ^ 2 / r) := by
            have h1 : (1 / 2 : ℝ) * ((C_cut2 / r ^ 2) * ((C_V3 + C_vol2) * r * A ^ 2)) =
                C_cut2 * ((1 / 2) * C_V3 + (1 / 2) * C_vol2) * (A ^ 2 / r) := by
              field_simp [hr_pos.ne']
            rw [h1]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simp only [C_lap]
            have : 0 ≤ C_V3 := by positivity
            have : 0 ≤ C_vol2 := by positivity
            nlinarith
    -- Term 2: `∫ φ ⟨∇φ, U t⟩ ‖V t‖² ≤ C_conv1 * (A³ / r)`
    have hT2 : (∫ x : Space, φ x * inner ℝ (grad φ x) (U t x) * ‖V t x‖ ^ 2) ≤
        C_conv1 * (A ^ 3 / r) := by
      have hgradφ_cont : Continuous (grad φ) := by
        have heq : grad φ = fun x => ∑ i : Fin 3, dx φ i x • direction i := by
          ext x j; simp [grad, Fin.sum_univ_three, direction_apply]; fin_cases j <;> simp
        rw [heq]
        refine continuous_fin3_sum_vec fun i => ?_
        have hdi : Continuous (dx φ i) := by
          show Continuous (fun x => fderiv ℝ φ x (direction i))
          exact (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
        exact hdi.smul continuous_const
      have hint2 : Integrable (fun x => φ x * inner ℝ (grad φ x) (U t x) * ‖V t x‖ ^ 2) volume :=
        (integrable_cutoff_mul_on isOpen_ball hφ_cd.continuous hφ_cs hφ_subR
          ((ContinuousOn.inner hgradφ_cont.continuousOn hUt_cd.continuousOn).mul
            ((hVt_cd.continuousOn.norm).pow 2))).congr
          (Eventually.of_forall fun x => by
            dsimp only [Pi.mul_apply]
            change φ x * (inner ℝ (grad φ x) (U t x) * ‖V t x‖ ^ 2) = _
            ring)
      have hint_dom2 : Integrable
          ((ball (0 : Space) R).indicator (fun x => (C_cut1 / r) * (‖V t x‖ ^ 3 + ‖U t x‖ ^ 3)))
          volume :=
        (integrable_indicator_iff measurableSet_ball).2
          ((hV_int3.add hU_int3).const_mul (C_cut1 / r))
      calc (∫ x : Space, φ x * inner ℝ (grad φ x) (U t x) * ‖V t x‖ ^ 2)
          ≤ ∫ x : Space, (ball (0 : Space) R).indicator
              (fun z => (C_cut1 / r) * (‖V t z‖ ^ 3 + ‖U t z‖ ^ 3)) x := by
            refine integral_mono hint2 hint_dom2 fun x => ?_
            by_cases hx : x ∈ ball (0 : Space) R
            · simp only [indicator_of_mem hx]
              have hφ_le1 : |φ x| ≤ 1 := by
                rw [abs_of_nonneg (localCutoff_nonneg y r x)]
                exact localCutoff_le_one y r x
              have hcs_in : |inner ℝ (grad φ x) (U t x)| ≤ (C_cut1 / r) * ‖U t x‖ :=
                (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (hCut y r hr_pos x).1 (norm_nonneg _))
              have hyoung : ‖V t x‖ ^ 2 * ‖U t x‖ ≤ ‖V t x‖ ^ 3 + ‖U t x‖ ^ 3 := by
                have := young_three_halves_three (sq_nonneg ‖V t x‖) (norm_nonneg (U t x))
                have h23 : (‖V t x‖ ^ 2) ^ (3 / 2 : ℝ) = ‖V t x‖ ^ 3 := by
                  have h23' : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
                  rw [← Real.rpow_natCast ‖V t x‖ 2, ← Real.rpow_mul (norm_nonneg _),
                    h23', Real.rpow_natCast]
                rwa [h23] at this
              have h1 : φ x * inner ℝ (grad φ x) (U t x) * ‖V t x‖ ^ 2 ≤
                  |φ x| * |inner ℝ (grad φ x) (U t x)| * ‖V t x‖ ^ 2 := by
                rw [← abs_mul]
                exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
              calc φ x * inner ℝ (grad φ x) (U t x) * ‖V t x‖ ^ 2
                  ≤ 1 * ((C_cut1 / r) * ‖U t x‖) * ‖V t x‖ ^ 2 :=
                    h1.trans (mul_le_mul_of_nonneg_right
                      (mul_le_mul hφ_le1 hcs_in (abs_nonneg _) zero_le_one) (sq_nonneg _))
                _ = (C_cut1 / r) * (‖V t x‖ ^ 2 * ‖U t x‖) := by ring
                _ ≤ (C_cut1 / r) * (‖V t x‖ ^ 3 + ‖U t x‖ ^ 3) :=
                    mul_le_mul_of_nonneg_left hyoung (by positivity)
            · have hnot : x ∉ tsupport φ := fun h => hx (hφ_subR h)
              have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
              simp only [indicator_of_notMem hx, not_false_eq_true, hφ0, mul_zero, zero_mul, le_rfl]
        _ = (C_cut1 / r) * ((∫ x in ball 0 R, ‖V t x‖ ^ 3) + (∫ x in ball 0 R, ‖U t x‖ ^ 3)) := by
            rw [integral_indicator measurableSet_ball, integral_const_mul,
              integral_add hV_int3 hU_int3]
        _ ≤ (C_cut1 / r) * (C_V3 * A ^ 3 + A ^ 3) :=
            mul_le_mul_of_nonneg_left (add_le_add hV_le3' hU_le3) (by positivity)
        _ = C_conv1 * (A ^ 3 / r) := by simp only [C_conv1]; ring
    -- Term 3: `∫ φ² ⟨(U t · ∇) b t, V t⟩ ≤ C_conv2 * A³`
    have hT3 : (∫ x : Space, inner ℝ (fderiv ℝ (b t) x (U t x)) ((φ x) ^ 2 • V t x)) ≤
        C_conv2 * A ^ 3 := by
      have hconst2r : IntegrableOn (fun _ : Space => A ^ 2) (ball y (2 * r)) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hV_int3_2r : IntegrableOn (fun x => ‖V t x‖ ^ 3) (ball y (2 * r)) volume :=
        hV_int3.mono_set hB2r_R
      have hU_int3_2r : IntegrableOn (fun x => ‖U t x‖ ^ 3) (ball y (2 * r)) volume :=
        hU_int3.mono_set hB2r_R
      have hint_dom3 : Integrable
          ((ball y (2 * r)).indicator
            (fun x => 2 * |C_b| * A * ((‖V t x‖ ^ 3 + ‖U t x‖ ^ 3) / A + A ^ 2))) volume :=
        (integrable_indicator_iff measurableSet_ball).2
          ((((hV_int3_2r.add hU_int3_2r).div_const A).add hconst2r).const_mul (2 * |C_b| * A))
      calc (∫ x : Space, inner ℝ (fderiv ℝ (b t) x (U t x)) ((φ x) ^ 2 • V t x))
          ≤ ∫ x : Space, (ball y (2 * r)).indicator
              (fun z => 2 * |C_b| * A * ((‖V t z‖ ^ 3 + ‖U t z‖ ^ 3) / A + A ^ 2)) x := by
            refine integral_mono hi_convb hint_dom3 fun x => ?_
            by_cases hx : x ∈ ball y (2 * r)
            · simp only [indicator_of_mem hx]
              have hxR : x ∈ ball (0 : Space) R := hB2r_R hx
              have hdb_le : ‖fderiv ℝ (b t) x‖ ≤ 2 * |C_b| * A := by
                have h1 := (H.b_pointwise_bounds ht hxR).2
                rw [hCb_abs] at h1
                have hR2 : 1 ≤ R ^ 2 := by nlinarith [H.hR100]
                have h2 : A / R ^ 2 ≤ A := div_le_self hA_pos.le hR2
                exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
              have hφ2_le1 : (φ x) ^ 2 ≤ 1 := by
                nlinarith [localCutoff_nonneg y r x, localCutoff_le_one y r x]
              have hinner_le : inner ℝ (fderiv ℝ (b t) x (U t x)) ((φ x) ^ 2 • V t x) ≤
                  (2 * |C_b| * A) * (‖U t x‖ * ‖V t x‖) := by
                rw [inner_smul_right]
                have h1 : inner ℝ (fderiv ℝ (b t) x (U t x)) (V t x) ≤
                    ‖fderiv ℝ (b t) x‖ * ‖U t x‖ * ‖V t x‖ := by
                  calc inner ℝ (fderiv ℝ (b t) x (U t x)) (V t x)
                      ≤ ‖fderiv ℝ (b t) x (U t x)‖ * ‖V t x‖ := real_inner_le_norm _ _
                    _ ≤ (‖fderiv ℝ (b t) x‖ * ‖U t x‖) * ‖V t x‖ :=
                        mul_le_mul_of_nonneg_right ((fderiv ℝ (b t) x).le_opNorm (U t x))
                          (norm_nonneg _)
                have hnn : 0 ≤ ‖fderiv ℝ (b t) x‖ * ‖U t x‖ * ‖V t x‖ := by positivity
                calc (φ x) ^ 2 * inner ℝ (fderiv ℝ (b t) x (U t x)) (V t x)
                    ≤ (φ x) ^ 2 * (‖fderiv ℝ (b t) x‖ * ‖U t x‖ * ‖V t x‖) :=
                      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
                  _ ≤ 1 * (‖fderiv ℝ (b t) x‖ * ‖U t x‖ * ‖V t x‖) :=
                      mul_le_mul_of_nonneg_right hφ2_le1 hnn
                  _ ≤ (2 * |C_b| * A) * (‖U t x‖ * ‖V t x‖) := by
                      rw [one_mul, mul_assoc]
                      exact mul_le_mul_of_nonneg_right hdb_le (by positivity)
              have huv : ‖U t x‖ * ‖V t x‖ ≤ (‖V t x‖ ^ 3 + ‖U t x‖ ^ 3) / A + A ^ 2 := by
                let u1 : ℝ := ‖U t x‖ / A
                let v1 : ℝ := ‖V t x‖ / A
                have hu1 : u1 ^ 2 ≤ u1 ^ 3 + 1 := sq_le_cube_add_one (by positivity)
                have hv1 : v1 ^ 2 ≤ v1 ^ 3 + 1 := sq_le_cube_add_one (by positivity)
                have hprod : u1 * v1 ≤ u1 ^ 3 + v1 ^ 3 + 1 := by
                  nlinarith [sq_nonneg (u1 - v1), pow_nonneg (div_nonneg (norm_nonneg (U t x)) hA_pos.le) 3,
                    pow_nonneg (div_nonneg (norm_nonneg (V t x)) hA_pos.le) 3]
                have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg A)
                have hEq1 : A ^ 2 * (u1 * v1) = ‖U t x‖ * ‖V t x‖ := by
                  simp only [u1, v1]; field_simp [hA_pos.ne']
                have hEq2 : A ^ 2 * (u1 ^ 3 + v1 ^ 3 + 1) =
                    (‖V t x‖ ^ 3 + ‖U t x‖ ^ 3) / A + A ^ 2 := by
                  simp only [u1, v1]; field_simp [hA_pos.ne']; ring
                linarith
              exact hinner_le.trans (mul_le_mul_of_nonneg_left huv (by positivity))
            · have hnot : x ∉ tsupport φ := fun h => hx (hφ_sub2r h)
              have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
              simp only [indicator_of_notMem hx, not_false_eq_true, hφ0, sq, zero_mul, zero_smul,
                inner_zero_right, le_rfl]
        _ = 2 * |C_b| * A * (((∫ x in ball y (2 * r), ‖V t x‖ ^ 3) +
              (∫ x in ball y (2 * r), ‖U t x‖ ^ 3)) / A +
                volume.real (ball y (2 * r)) * A ^ 2) := by
            have hVU_int : IntegrableOn (fun x => ‖V t x‖ ^ 3 + ‖U t x‖ ^ 3)
                (ball y (2 * r)) volume := hV_int3_2r.add hU_int3_2r
            rw [integral_indicator measurableSet_ball, integral_const_mul,
              integral_add (hVU_int.div_const A) hconst2r,
              integral_div, integral_add hV_int3_2r hU_int3_2r, setIntegral_const, smul_eq_mul]
        _ ≤ 2 * |C_b| * A * ((C_V3 * A ^ 3 + A ^ 3) / A + (8 * C_vol2) * A ^ 2) := by
            have hV3_2r : (∫ x in ball y (2 * r), ‖V t x‖ ^ 3) ≤ C_V3 * A ^ 3 :=
              (setIntegral_mono_set hV_int3
                (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) 3)
                (Eventually.of_forall hB2r_R)).trans hV_le3'
            have hU3_2r : (∫ x in ball y (2 * r), ‖U t x‖ ^ 3) ≤ A ^ 3 :=
              (setIntegral_mono_set hU_int3
                (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) 3)
                (Eventually.of_forall hB2r_R)).trans hU_le3
            have hvol_le : volume.real (ball y (2 * r)) ≤ 8 * C_vol2 := by
              rw [volume_real_ball y (by positivity)]
              simp only [C_vol2]
              have hr3 : r ^ 3 ≤ 8 := by
                have hr2 : r ^ 2 ≤ 4 := by nlinarith
                nlinarith
              nlinarith [Real.pi_pos]
            gcongr
        _ = C_conv2 * A ^ 3 := by
            simp only [C_conv2]
            field_simp [hA_pos.ne']
    -- Term 4: `∫ 2 φ P₀ ⟨∇φ, V t⟩ ≤ C_press * (A³ / r)`
    have hT4 : (∫ x : Space, 2 * φ x * P₀ t x * inner ℝ (grad φ x) (V t x)) ≤
        C_press * (A ^ 3 / r) := by
      have hgradφ_cont : Continuous (grad φ) := by
        have heq : grad φ = fun x => ∑ i : Fin 3, dx φ i x • direction i := by
          ext x j; simp [grad, Fin.sum_univ_three, direction_apply]; fin_cases j <;> simp
        rw [heq]
        refine continuous_fin3_sum_vec fun i => ?_
        have hdi : Continuous (dx φ i) := by
          show Continuous (fun x => fderiv ℝ φ x (direction i))
          exact (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
        exact hdi.smul continuous_const
      have hint4 : Integrable (fun x => 2 * φ x * P₀ t x * inner ℝ (grad φ x) (V t x)) volume :=
        (integrable_cutoff_mul_on isOpen_ball (continuous_const.mul hφ_cd.continuous)
          hφ_cs.mul_left
          ((closure_mono (by
            intro z hz; rw [Function.mem_support] at hz ⊢; exact fun h0 => hz (by simp [h0]))).trans
            hφ_subR)
          (hPt_cd.continuousOn.mul (ContinuousOn.inner hgradφ_cont.continuousOn hVt_cd.continuousOn))).congr
          (Eventually.of_forall fun x => by
            dsimp only [Pi.mul_apply]
            change (2 * φ x) * (P₀ t x * inner ℝ (grad φ x) (V t x)) = _
            ring)
      have hint_dom4 : Integrable
          ((ball (0 : Space) R).indicator
            (fun x => (2 * C_cut1 / r) * (|P₀ t x| ^ (3 / 2 : ℝ) + ‖V t x‖ ^ 3))) volume :=
        (integrable_indicator_iff measurableSet_ball).2
          ((hP_int32.add hV_int3).const_mul (2 * C_cut1 / r))
      calc (∫ x : Space, 2 * φ x * P₀ t x * inner ℝ (grad φ x) (V t x))
          ≤ ∫ x : Space, (ball (0 : Space) R).indicator
              (fun z => (2 * C_cut1 / r) * (|P₀ t z| ^ (3 / 2 : ℝ) + ‖V t z‖ ^ 3)) x := by
            refine integral_mono hint4 hint_dom4 fun x => ?_
            by_cases hx : x ∈ ball (0 : Space) R
            · simp only [indicator_of_mem hx]
              have hφ_le1 : |φ x| ≤ 1 := by
                rw [abs_of_nonneg (localCutoff_nonneg y r x)]; exact localCutoff_le_one y r x
              have hcs_in : |inner ℝ (grad φ x) (V t x)| ≤ (C_cut1 / r) * ‖V t x‖ :=
                (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (hCut y r hr_pos x).1 (norm_nonneg _))
              have hyoung : |P₀ t x| * ‖V t x‖ ≤ |P₀ t x| ^ (3 / 2 : ℝ) + ‖V t x‖ ^ 3 :=
                young_three_halves_three (abs_nonneg _) (norm_nonneg _)
              have h1 : 2 * φ x * P₀ t x * inner ℝ (grad φ x) (V t x) ≤
                  2 * |φ x| * |P₀ t x| * |inner ℝ (grad φ x) (V t x)| := by
                refine (le_abs_self _).trans (le_of_eq ?_)
                simp [abs_mul]
              calc 2 * φ x * P₀ t x * inner ℝ (grad φ x) (V t x)
                  ≤ 2 * 1 * |P₀ t x| * ((C_cut1 / r) * ‖V t x‖) := by
                    refine h1.trans ?_
                    have hmul1 : 2 * |φ x| * |P₀ t x| ≤ 2 * 1 * |P₀ t x| := by
                      nlinarith [abs_nonneg (P₀ t x)]
                    exact mul_le_mul hmul1 hcs_in (abs_nonneg _) (by positivity)
                _ = (2 * C_cut1 / r) * (|P₀ t x| * ‖V t x‖) := by ring
                _ ≤ (2 * C_cut1 / r) * (|P₀ t x| ^ (3 / 2 : ℝ) + ‖V t x‖ ^ 3) :=
                    mul_le_mul_of_nonneg_left hyoung (by positivity)
            · have hnot : x ∉ tsupport φ := fun h => hx (hφ_subR h)
              have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
              simp only [indicator_of_notMem hx, not_false_eq_true, hφ0, mul_zero, zero_mul, le_rfl]
        _ = (2 * C_cut1 / r) * ((∫ x in ball 0 R, |P₀ t x| ^ (3 / 2 : ℝ)) +
              (∫ x in ball 0 R, ‖V t x‖ ^ 3)) := by
            rw [integral_indicator measurableSet_ball, integral_const_mul,
              integral_add hP_int32 hV_int3]
        _ ≤ (2 * C_cut1 / r) * (C_P32 * A ^ 3 + C_V3 * A ^ 3) :=
            mul_le_mul_of_nonneg_left (add_le_add hP_le32 hV_le3') (by positivity)
        _ = C_press * (A ^ 3 / r) := by simp only [C_press]; ring
    have hrate_comb : C_lap * (A ^ 2 / r) + C_conv1 * (A ^ 3 / r) + C_conv2 * A ^ 3 +
        C_press * (A ^ 3 / r) ≤ C_rate * ((A ^ 2 + A ^ 3) / r + A ^ 3) := by
      have heq1 : (A ^ 2 + A ^ 3) / r = A ^ 2 / r + A ^ 3 / r := add_div _ _ _
      rw [heq1]
      simp only [C_rate]
      have h1 : 0 < A ^ 2 / r := by positivity
      have h2 : 0 < A ^ 3 / r := by positivity
      have h3 : 0 < A ^ 3 := by positivity
      have hcl : 0 ≤ C_lap := by positivity
      have hcc1 : 0 ≤ C_conv1 := by positivity
      have hcc2 : 0 ≤ C_conv2 := by positivity
      have hcp : 0 ≤ C_press := by positivity
      nlinarith
    linarith
  -- Time integration on `[s, σ]` for every `σ ∈ Icc s (s + h)`
  have hmain_σ : ∀ σ ∈ Icc s (s + h),
      (1 / 2 : ℝ) * (∫ x : Space, (φ x) ^ 2 * ‖V σ x‖ ^ 2) +
        (∫ t in Icc s σ, ∫ x : Space, (φ x) ^ 2 * gradSq (V t) x) ≤
          (1 / 2 : ℝ) * (C_s * (K + A) ^ 2 * r ^ 2) +
            C_rate * ((A ^ 2 + A ^ 3) * h / r + A ^ 3 * h) := by
    intro σ hσ
    have hsσ_sub : Icc s σ ⊆ Icc (-1 : ℝ) 0 := by
      intro t ht
      exact ⟨by linarith [hs.1, ht.1], by linarith [ht.2, hσ.2, hsh]⟩
    -- Pointwise 1D FTC for each `x : Space`
    have hftc_x : ∀ x : Space,
        (∫ t in Icc s σ, rhs_pt t x) =
          (1 / 2 : ℝ) * (φ x) ^ 2 * ‖V σ x‖ ^ 2 -
            (1 / 2 : ℝ) * (φ x) ^ 2 * ‖V s x‖ ^ 2 := by
      intro x
      by_cases hx : x ∈ ball (0 : Space) R
      · have hx2R : x ∈ ball (0 : Space) (2 * R) := hBR_2R hx
        let E_x : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * (φ x) ^ 2 * ‖V τ x‖ ^ 2
        have hEx_cont : ContinuousOn E_x (Icc s σ) := by
          have hVx_cont : ContinuousOn (fun τ => V τ x) (Icc (-1 : ℝ) 0) :=
            H.V_smooth.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              (fun τ hτ => ⟨hτ, hx2R⟩)
          exact continuousOn_const.mul ((hVx_cont.mono hsσ_sub).norm.pow 2)
        have hEx_deriv : ∀ t ∈ Ioo s σ, HasDerivAt E_x (rhs_pt t x) t := by
          intro t ht
          have ht_Ioo : t ∈ Ioo (-1 : ℝ) 0 :=
            ⟨by linarith [hs.1, ht.1], by linarith [ht.2, hσ.2, hsh]⟩
          have hV_at : ContDiffAt ℝ ∞ (Function.uncurry V) (t, x) :=
            (H.V_smooth.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)).contDiffAt
              ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht_Ioo, hx2R⟩)
          have hVx_diff : DifferentiableAt ℝ (fun τ => V τ x) t :=
            (hV_at.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
          have hnsq : HasDerivAt (fun τ => ‖V τ x‖ ^ 2)
              (2 * inner ℝ (V t x) (deriv (fun τ => V τ x) t)) t := by
            have h1 := hVx_diff.hasDerivAt.inner ℝ hVx_diff.hasDerivAt
            have heq : (fun τ => inner ℝ (V τ x) (V τ x)) = fun τ => ‖V τ x‖ ^ 2 := by
              ext τ; exact real_inner_self_eq_norm_sq (V τ x)
            rw [heq, real_inner_comm (deriv (fun τ => V τ x) t) (V t x), ← two_mul] at h1
            rw [real_inner_comm (V t x) (deriv (fun τ => V τ x) t)] at h1
            exact h1
          have hmul := hnsq.const_mul ((1 / 2 : ℝ) * (φ x) ^ 2)
          have hcorr : deriv (fun τ => V τ x) t = F_vec t x := by
            have := H.corrected_eq t ht_Ioo x hx
            have h1 := congrArg (fun u => u + lap (V t) x) this
            dsimp only [F_vec]
            ext j
            have hj := congrArg (fun u : Space => u j) h1
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at hj ⊢
            linarith
          convert hmul using 1
          rw [hcorr, real_inner_comm (F_vec t x) (V t x), hrhs_def t x]
          ring
        have hrhs_x_cont : ContinuousOn (fun t => rhs_pt t x) (Icc s σ) :=
          hrhs_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun t ht => ⟨hsσ_sub ht, trivial⟩)
        have hint_iv : IntervalIntegrable (fun t => rhs_pt t x) volume s σ :=
          hrhs_x_cont.intervalIntegrable_of_Icc hσ.1
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ.1
          hEx_cont hEx_deriv hint_iv
        rw [intervalIntegral.integral_of_le hσ.1,
          setIntegral_congr_set Ioc_ae_eq_Icc] at hftc
        exact hftc
      · have hnot : x ∉ tsupport φ := fun h => hx (hφ_subR h)
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have h0_pt : ∀ t : ℝ, rhs_pt t x = 0 := fun t => by
          rw [hrhs_def t x, hφ0]; ring
        simp only [h0_pt, hφ0, integral_zero, sq, mul_zero, zero_mul, sub_self]
    -- Joint integrability of `rhs_pt` on `Icc s σ ×ˢ univ`
    have hrhs_prod_int : IntegrableOn (Function.uncurry rhs_pt) (Icc s σ ×ˢ univ)
        (volume.prod volume) := by
      let K_box : Set (ℝ × Space) := Icc s σ ×ˢ closedBall y (2 * r)
      have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall y (2 * r))
      have hcont_K : ContinuousOn (Function.uncurry rhs_pt) K_box :=
        hrhs_cont.mono (Set.prod_mono hsσ_sub (subset_univ _))
      have hint_K : IntegrableOn (Function.uncurry rhs_pt) K_box (volume.prod volume) := by
        rw [← Measure.volume_eq_prod ℝ Space]
        exact hcont_K.integrableOn_compact hK_comp
      rw [← integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)]
      have heq_ind : (Icc s σ ×ˢ (univ : Set Space)).indicator (Function.uncurry rhs_pt) =
          K_box.indicator (Function.uncurry rhs_pt) := by
        ext ⟨t, x⟩
        by_cases ht : t ∈ Icc s σ
        · by_cases hx : x ∈ closedBall y (2 * r)
          · have h1 : (t, x) ∈ Icc s σ ×ˢ (univ : Set Space) := ⟨ht, trivial⟩
            have h2 : (t, x) ∈ K_box := ⟨ht, hx⟩
            simp only [indicator_of_mem, h1, h2]
          · have hx_not : x ∉ tsupport φ :=
              fun h => hx (ball_subset_closedBall (hφ_sub2r h))
            have h2 : (t, x) ∉ K_box := fun h => hx h.2
            have h1 : (t, x) ∈ Icc s σ ×ˢ (univ : Set Space) := ⟨ht, trivial⟩
            have h0 : rhs_pt t x = 0 := by
              rw [hrhs_def t x, image_eq_zero_of_notMem_tsupport hx_not]; ring
            simp only [Function.uncurry, indicator_of_mem h1, indicator_of_notMem h2,
              not_false_eq_true, h0]
        · have h1 : (t, x) ∉ Icc s σ ×ˢ (univ : Set Space) := fun h => ht h.1
          have h2 : (t, x) ∉ K_box := fun h => ht h.1
          simp only [indicator_of_notMem, h1, h2, not_false_eq_true]
      rw [heq_ind, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_closedBall)]
      exact hint_K
    -- Joint integrability of `(φ x)² * gradSq (V t) x` on `Icc s σ ×ˢ univ`
    have hgrad_prod_int : IntegrableOn
        (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2)
        (Icc s σ ×ˢ univ) (volume.prod volume) := by
      let K_box : Set (ℝ × Space) := Icc s σ ×ˢ closedBall y (2 * r)
      have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall y (2 * r))
      have hK_sub : K_box ⊆ Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) (2 * R) :=
        Set.prod_mono hsσ_sub
          ((closedBall_subset_ball (by linarith : 2 * r < 3 * r)).trans
            (by
              intro z hz; rw [mem_ball, dist_eq_norm] at hz; rw [mem_ball_zero_iff] at hy ⊢
              have htri : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by simpa using norm_add_le y (z - y)
              linarith [H.hR100]))
      have hgs_cont : ContinuousOn (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2) K_box := by
        have h1 : ContinuousOn (fun p : ℝ × Space => (φ p.2) ^ 2) K_box :=
          ((hφ_cd.continuous.pow 2).comp continuous_snd).continuousOn
        have h2 : ContinuousOn (fun p : ℝ × Space => gradSq (V p.1) p.2)
            (Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) (2 * R)) := by
          refine continuousOn_fin3_sum_vec fun i => ?_
          exact ((smooth_dx (by norm_num) isOpen_ball H.V_smooth i).continuousOn.norm).pow 2
        exact h1.mul (h2.mono hK_sub)
      have hint_K : IntegrableOn (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2)
          K_box (volume.prod volume) := by
        rw [← Measure.volume_eq_prod ℝ Space]
        exact hgs_cont.integrableOn_compact hK_comp
      rw [← integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)]
      have heq_ind : (Icc s σ ×ˢ (univ : Set Space)).indicator
          (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2) =
          K_box.indicator (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2) := by
        ext ⟨t, x⟩
        by_cases ht : t ∈ Icc s σ
        · by_cases hx : x ∈ closedBall y (2 * r)
          · have h1 : (t, x) ∈ Icc s σ ×ˢ (univ : Set Space) := ⟨ht, trivial⟩
            have h2 : (t, x) ∈ K_box := ⟨ht, hx⟩
            simp only [indicator_of_mem, h1, h2]
          · have hx_not : x ∉ tsupport φ :=
              fun h => hx (ball_subset_closedBall (hφ_sub2r h))
            have h1 : (t, x) ∈ Icc s σ ×ˢ (univ : Set Space) := ⟨ht, trivial⟩
            have h2 : (t, x) ∉ K_box := fun h => hx h.2
            have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx_not
            simp only [indicator_of_mem h1, indicator_of_notMem h2, not_false_eq_true, hφ0,
              sq, zero_mul]
        · have h1 : (t, x) ∉ Icc s σ ×ˢ (univ : Set Space) := fun h => ht h.1
          have h2 : (t, x) ∉ K_box := fun h => ht h.1
          simp only [indicator_of_notMem, h1, h2, not_false_eq_true]
      rw [heq_ind, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_closedBall)]
      exact hint_K
    -- Swap spatial and temporal integrals of `rhs_pt`
    have hswap : (∫ t in Icc s σ, ∫ x : Space, rhs_pt t x) =
        (1 / 2 : ℝ) * (∫ x : Space, (φ x) ^ 2 * ‖V σ x‖ ^ 2) -
          (1 / 2 : ℝ) * (∫ x : Space, (φ x) ^ 2 * ‖V s x‖ ^ 2) := by
      have hprod' : Integrable (Function.uncurry rhs_pt) ((volume.restrict (Icc s σ)).prod volume) := by
        simpa only [Measure.restrict_univ] using
          (show Integrable (Function.uncurry rhs_pt)
            ((volume.restrict (Icc s σ)).prod (volume.restrict univ)) by
              rw [Measure.prod_restrict]; exact hrhs_prod_int)
      rw [integral_integral_swap hprod']
      simp_rw [hftc_x]
      have hint_Vσ : Integrable (fun x => (1 / 2 : ℝ) * (φ x) ^ 2 * ‖V σ x‖ ^ 2) volume := by
        have hσ_Icc : σ ∈ Icc (-1 : ℝ) 0 := hsσ_sub ⟨hσ.1, le_rfl⟩
        exact ((integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR
          ((((smooth_slice_contDiffOn H.V_smooth hσ_Icc).continuousOn.mono hBR_2R).norm).pow 2)).const_mul
          (1 / 2 : ℝ)).congr (Eventually.of_forall fun x => by simp only [Pi.pow_apply]; ring)
      have hint_Vs : Integrable (fun x => (1 / 2 : ℝ) * (φ x) ^ 2 * ‖V s x‖ ^ 2) volume := by
        have hs_Icc : s ∈ Icc (-1 : ℝ) 0 := hsσ_sub ⟨le_rfl, hσ.1⟩
        exact ((integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR
          ((((smooth_slice_contDiffOn H.V_smooth hs_Icc).continuousOn.mono hBR_2R).norm).pow 2)).const_mul
          (1 / 2 : ℝ)).congr (Eventually.of_forall fun x => by simp only [Pi.pow_apply]; ring)
      rw [integral_sub hint_Vσ hint_Vs]
      have hpull : ∀ v_fn : Space → Space,
          (∫ x : Space, (1 / 2 : ℝ) * (φ x) ^ 2 * ‖v_fn x‖ ^ 2) =
            (1 / 2 : ℝ) * ∫ x : Space, (φ x) ^ 2 * ‖v_fn x‖ ^ 2 := by
        intro v_fn
        simp_rw [mul_assoc]
        exact integral_const_mul (1 / 2 : ℝ) _
      rw [hpull (V σ), hpull (V s)]
    have hint_t_rhs : IntegrableOn (fun t => ∫ x : Space, rhs_pt t x) (Icc s σ) volume := by
      have := (on_prod hrhs_prod_int).integral_prod_left
      simpa [IntegrableOn, Measure.restrict_univ, Function.uncurry] using this
    have hint_t_grad : IntegrableOn (fun t => ∫ x : Space, (φ x) ^ 2 * gradSq (V t) x)
        (Icc s σ) volume := by
      have := (on_prod hgrad_prod_int).integral_prod_left
      simpa [IntegrableOn, Measure.restrict_univ] using this
    have hint_t_const : IntegrableOn
        (fun _ : ℝ => C_rate * ((A ^ 2 + A ^ 3) / r + A ^ 3)) (Icc s σ) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have htime_le : (∫ t in Icc s σ, ∫ x : Space, rhs_pt t x) +
        (∫ t in Icc s σ, ∫ x : Space, (φ x) ^ 2 * gradSq (V t) x) ≤
          C_rate * ((A ^ 2 + A ^ 3) * h / r + A ^ 3 * h) := by
      have hint_rhs_plus_grad : IntegrableOn
          (fun t => (∫ x : Space, rhs_pt t x) + (∫ x : Space, (φ x) ^ 2 * gradSq (V t) x))
          (Icc s σ) volume := hint_t_rhs.add hint_t_grad
      rw [← integral_add hint_t_rhs hint_t_grad]
      calc (∫ t in Icc s σ, ((∫ x : Space, rhs_pt t x) +
              (∫ x : Space, (φ x) ^ 2 * gradSq (V t) x)))
          ≤ ∫ _t in Icc s σ, (C_rate * ((A ^ 2 + A ^ 3) / r + A ^ 3)) :=
            setIntegral_mono_on hint_rhs_plus_grad hint_t_const measurableSet_Icc
              (fun t ht => hspatial_bound t (hsσ_sub ht))
        _ = (σ - s) * (C_rate * ((A ^ 2 + A ^ 3) / r + A ^ 3)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hσ.1]
        _ ≤ h * (C_rate * ((A ^ 2 + A ^ 3) / r + A ^ 3)) :=
            mul_le_mul_of_nonneg_right (by linarith [hσ.2]) (by positivity)
        _ = C_rate * ((A ^ 2 + A ^ 3) * h / r + A ^ 3 * h) := by
            field_simp [hr_pos.ne']
    linarith [hInit_φV2]
  -- Extract the kinetic energy bound at every `σ ∈ Icc s (s + h)` and Dirichlet bound at `σ = s + h`
  have hBr_R : ball y r ⊆ ball (0 : Space) R := (ball_subset_ball (by linarith)).trans hB2r_R
  constructor
  · intro σ hσ
    have hσ_Icc : σ ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hs.1, hσ.1], by linarith [hσ.2, hsh]⟩
    have h1 := hmain_σ σ hσ
    have hgrad_nn : 0 ≤ ∫ t in Icc s σ, ∫ x : Space, (φ x) ^ 2 * gradSq (V t) x :=
      integral_nonneg fun t => integral_nonneg fun x =>
        mul_nonneg (sq_nonneg _) (gradSq_nonneg _ _)
    have hint_φVσ : Integrable (fun x => (φ x) ^ 2 * ‖V σ x‖ ^ 2) volume :=
      integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR
        ((((smooth_slice_contDiffOn H.V_smooth hσ_Icc).continuousOn.mono hBR_2R).norm).pow 2)
    have hBr_le : (∫ x in ball y r, ‖V σ x‖ ^ 2) ≤ ∫ x : Space, (φ x) ^ 2 * ‖V σ x‖ ^ 2 := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono
        ((integrable_indicator_iff measurableSet_ball).2
          ((((((smooth_slice_contDiffOn H.V_smooth hσ_Icc).continuousOn.mono hclR_2R).norm).pow
            2).integrableOn_compact (isCompact_closedBall 0 R)).mono_set
            (hBr_R.trans ball_subset_closedBall)))
        hint_φVσ fun x => ?_
      by_cases hx : x ∈ ball y r
      · simp only [indicator_of_mem hx, φ, localCutoff_eq_one hr_pos (ball_subset_closedBall hx),
          one_pow, one_mul, le_rfl]
      · simp only [indicator_of_notMem hx, not_false_eq_true]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2 : (∫ x in ball y r, ‖V σ x‖ ^ 2) ≤
        C_s * (K + A) ^ 2 * r ^ 2 + 2 * C_rate * ((A ^ 2 + A ^ 3) * h / r + A ^ 3 * h) := by
      linarith
    refine h2.trans ?_
    simp only [C_ste]
    have hp1 : 0 ≤ (K + A) ^ 2 * r ^ 2 := by positivity
    have hp2 : 0 ≤ (A ^ 2 + A ^ 3) * h / r + A ^ 3 * h := by positivity
    have hCs_nn : 0 ≤ C_s := by positivity
    have hCr_nn : 0 ≤ C_rate := by positivity
    nlinarith
  · have hsh_mem : s + h ∈ Icc s (s + h) := ⟨by linarith, le_rfl⟩
    have h1 := hmain_σ (s + h) hsh_mem
    have hkin_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x : Space, (φ x) ^ 2 * ‖V (s + h) x‖ ^ 2 :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hs_sh_sub : Icc s (s + h) ⊆ Icc (-1 : ℝ) 0 :=
      fun t ht => ⟨by linarith [hs.1, ht.1], by linarith [ht.2, hsh]⟩
    have hgrad_Br_int : IntegrableOn (fun t => ∫ x in ball y r, gradSq (V t) x)
        (Icc s (s + h)) volume := by
      let K_box : Set (ℝ × Space) := Icc s (s + h) ×ˢ closedBall (0 : Space) R
      have hgs_K : ContinuousOn (fun p : ℝ × Space => gradSq (V p.1) p.2) K_box := by
        refine (continuousOn_fin3_sum_vec fun i =>
          ((smooth_dx (by norm_num) isOpen_ball H.V_smooth i).continuousOn.norm).pow 2).mono ?_
        exact Set.prod_mono hs_sh_sub hclR_2R
      have hprod : IntegrableOn (fun p : ℝ × Space => gradSq (V p.1) p.2)
          (Icc s (s + h) ×ˢ ball y r) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod ℝ Space]
        exact (hgs_K.integrableOn_compact
          (isCompact_Icc.prod (isCompact_closedBall 0 R))).mono_set
          (Set.prod_mono Subset.rfl (hBr_R.trans ball_subset_closedBall))
      exact (on_prod hprod).integral_prod_left
    have hgrad_φ_int : IntegrableOn (fun t => ∫ x : Space, (φ x) ^ 2 * gradSq (V t) x)
        (Icc s (s + h)) volume := by
      let K_box : Set (ℝ × Space) := Icc s (s + h) ×ˢ closedBall y (2 * r)
      have hK_sub : K_box ⊆ Icc (-1 : ℝ) 0 ×ˢ ball (0 : Space) (2 * R) :=
        Set.prod_mono hs_sh_sub (by
          intro z hz; rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball_zero_iff] at hy ⊢
          have htri : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by simpa using norm_add_le y (z - y)
          linarith [H.hR100])
      have hgs_cont : ContinuousOn (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2) K_box :=
        (((hφ_cd.continuous.pow 2).comp continuous_snd).continuousOn).mul
          ((continuousOn_fin3_sum_vec fun i =>
            ((smooth_dx (by norm_num) isOpen_ball H.V_smooth i).continuousOn.norm).pow 2).mono hK_sub)
      have hint_K : IntegrableOn (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2)
          K_box (volume.prod volume) := by
        rw [← Measure.volume_eq_prod ℝ Space]
        exact hgs_cont.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall y (2 * r)))
      have hprod_univ : IntegrableOn (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2)
          (Icc s (s + h) ×ˢ univ) (volume.prod volume) := by
        rw [← integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)]
        have heq_ind : (Icc s (s + h) ×ˢ (univ : Set Space)).indicator
            (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2) =
            K_box.indicator (fun p : ℝ × Space => (φ p.2) ^ 2 * gradSq (V p.1) p.2) := by
          ext ⟨t, x⟩
          by_cases ht : t ∈ Icc s (s + h)
          · by_cases hx : x ∈ closedBall y (2 * r)
            · have h1' : (t, x) ∈ Icc s (s + h) ×ˢ (univ : Set Space) := ⟨ht, trivial⟩
              have h2' : (t, x) ∈ K_box := ⟨ht, hx⟩
              simp only [indicator_of_mem, h1', h2']
            · have hx_not : x ∉ tsupport φ :=
                fun h => hx (ball_subset_closedBall (hφ_sub2r h))
              have h1' : (t, x) ∈ Icc s (s + h) ×ˢ (univ : Set Space) := ⟨ht, trivial⟩
              have h2' : (t, x) ∉ K_box := fun h => hx h.2
              have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx_not
              simp only [indicator_of_mem h1', indicator_of_notMem h2', not_false_eq_true, hφ0,
                sq, zero_mul]
          · have h1' : (t, x) ∉ Icc s (s + h) ×ˢ (univ : Set Space) := fun h => ht h.1
            have h2' : (t, x) ∉ K_box := fun h => ht h.1
            simp only [indicator_of_notMem, h1', h2', not_false_eq_true]
        rw [heq_ind, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_closedBall)]
        exact hint_K
      simpa [IntegrableOn, Measure.restrict_univ] using (on_prod hprod_univ).integral_prod_left
    have hdir_le : (∫ t in Icc s (s + h), ∫ x in ball y r, gradSq (V t) x) ≤
        ∫ t in Icc s (s + h), ∫ x : Space, (φ x) ^ 2 * gradSq (V t) x := by
      refine setIntegral_mono_on hgrad_Br_int hgrad_φ_int measurableSet_Icc fun t ht => ?_
      have ht_Icc : t ∈ Icc (-1 : ℝ) 0 := hs_sh_sub ht
      have hgs_Br : IntegrableOn (fun x => gradSq (V t) x) (ball y r) volume := by
        have hcl : ContinuousOn (fun x => gradSq (V t) x) (closedBall 0 R) :=
          (continuousOn_fin3_sum_vec fun i =>
            ((smooth_slice_contDiffOn (smooth_dx (by norm_num) isOpen_ball H.V_smooth i)
              ht_Icc).continuousOn.norm).pow 2).mono hclR_2R
        exact (hcl.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
          (hBr_R.trans ball_subset_closedBall)
      have hgs_φ : Integrable (fun x => (φ x) ^ 2 * gradSq (V t) x) volume :=
        integrable_cutoff_mul_on isOpen_ball (hφ_cd.continuous.pow 2) hφ2_cs hφ2_subR
          ((continuousOn_fin3_sum_vec fun i =>
            ((smooth_slice_contDiffOn (smooth_dx (by norm_num) isOpen_ball H.V_smooth i)
              ht_Icc).continuousOn.norm).pow 2).mono hBR_2R)
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono ((integrable_indicator_iff measurableSet_ball).2 hgs_Br) hgs_φ fun x => ?_
      by_cases hx : x ∈ ball y r
      · simp only [indicator_of_mem hx, φ, localCutoff_eq_one hr_pos (ball_subset_closedBall hx),
          one_pow, one_mul, le_rfl]
      · simp only [indicator_of_notMem hx, not_false_eq_true]
        exact mul_nonneg (sq_nonneg _) (gradSq_nonneg _ _)
    have h2 : (∫ t in Icc s (s + h), ∫ x in ball y r, gradSq (V t) x) ≤
        (1 / 2 : ℝ) * (C_s * (K + A) ^ 2 * r ^ 2) +
          C_rate * ((A ^ 2 + A ^ 3) * h / r + A ^ 3 * h) := by
      linarith
    refine h2.trans ?_
    simp only [C_ste]
    have hp1 : 0 ≤ (K + A) ^ 2 * r ^ 2 := by positivity
    have hp2 : 0 ≤ (A ^ 2 + A ^ 3) * h / r + A ^ 3 * h := by positivity
    have hCs_nn : 0 ≤ C_s := by positivity
    have hCr_nn : 0 ≤ C_rate := by positivity
    nlinarith

end ShortTimeEnergy
end CriticalFlow.Short
