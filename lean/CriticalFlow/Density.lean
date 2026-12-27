-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.LogBlocks

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

theorem cubeMass_log_lower_bound_of_persistence
    {u : Velocity} {pressure : Pressure} {H : ℝ → ℝ} {p : Space}
    {T r₀ L K : ℝ}
    (hT : 0 < T) (hr₀ : 0 < r₀) (hr₀T : r₀ < Real.sqrt T) (_hL : 0 ≤ L) (hK : 2 ≤ K)
    (_hflow : ClassicalFlow u pressure (Ico 0 T))
    {c₀ D : ℝ} (hc₀ : 0 < c₀) (hρ_ev : lowerDensity H r₀ L c₀)
    (hmass : ∀ (v : Space → Space) (x : Space) (r K : ℝ) (S : Set Space),
      0 < r → 2 ≤ K → S ⊆ ball x (K*r) →
      IntegrableOn (fun y => ‖v y‖^3) S volume →
      r * Real.exp (-K) ≤ energy v S → Real.exp (-(D*K)) ≤ cubeMass v S)
    (hpersist : ∀ r : ℝ, 0 < r → r ≤ Real.sqrt T → H r ≤ L →
      ∀ t : ℝ, T - r ^ 2 / K ≤ t → t < T →
        r * Real.exp (-K) ≤ energy (u t) (annulus p (r / 2) (K * r)))
    (hL3 : ∀ t ∈ Ico 0 T, Integrable (fun x => ‖u t x‖ ^ 3) volume) :
    ∀ B : Set Space, IsOpen B → p ∈ B → ∀ᶠ t in 𝓝[<] T,
      (c₀ * Real.exp (-(D*K)) / (8 * (2*K))) * Real.log ((T - t)⁻¹) ≤ cubeMass (u t) B := by
  unfold lowerDensity at hρ_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hρ_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ_ev
  have hK_pos : 0 < K := by linarith
  let q : ℝ := 2 * K
  have hq_gt_one : 1 < q := by dsimp [q]; linarith
  have hq_pos : 0 < q := by linarith
  let c : ℝ := c₀ * Real.exp (-(D*K)) / (8 * q)
  intro B hB_open hpB
  obtain ⟨εB, hεB_pos, hball_B⟩ := Metric.isOpen_iff.mp hB_open p hpB
  let r₁ : ℝ := min r₀ (εB / (2 * K))
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (by positivity)
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hKr₁_lt_εB : K * r₁ < εB := by
    have hle : r₁ ≤ εB / (2 * K) := min_le_right _ _
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    calc
      K * r₁ ≤ K * (εB / (2 * K)) := mul_le_mul_of_nonneg_left hle hK_pos.le
      _ = εB / 2 := by field_simp
      _ < εB := by linarith
  have hball_r₁_B : ball p (K * r₁) ⊆ B :=
    (ball_subset_ball hKr₁_lt_εB.le).trans hball_B
  let η₁ : ℝ := min T (1 / 2)
  let η₂ : ℝ := min ((r₁ * (q⁻¹) ^ 2) ^ 2 / K) ((δ / (2 * q ^ 2)) ^ 2 / K)
  let M_off : ℝ :=
    max ((r₀ - r₁) * r₁⁻¹ - c₀ * Real.log (r₀ / (q ^ 2 * Real.sqrt K))) 0
  let η : ℝ := min (min η₁ η₂) (Real.exp (-((4 / c₀) * M_off)))
  have hη_pos : 0 < η := by
    refine lt_min (lt_min (lt_min hT (by norm_num)) (lt_min (by positivity) (by positivity))) ?_
    positivity
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds (by linarith : T - η < T) (by linarith : T < T + η)] with t ht_Ioo ht_lt
  have ht_gt : T - η < t := ht_Ioo.1
  let τ : ℝ := T - t
  have hτ_pos : 0 < τ := sub_pos.mpr ht_lt
  have hτ_lt_η : τ < η := by dsimp [τ]; linarith
  have hτ_le_η₁ : τ ≤ η₁ := hτ_lt_η.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ_le_η₂ : τ ≤ η₂ := hτ_lt_η.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ_le_exp : τ ≤ Real.exp (-((4 / c₀) * M_off)) :=
    hτ_lt_η.le.trans (min_le_right _ _)
  have ht_nonneg : 0 ≤ t := by
    have hτT : τ ≤ T := hτ_le_η₁.trans (min_le_left _ _)
    dsimp [τ] at hτT
    linarith
  have ht_Ico : t ∈ Ico 0 T := ⟨ht_nonneg, ht_lt⟩
  let s_min : ℝ := Real.sqrt (K * τ)
  have hs_min_pos : 0 < s_min := Real.sqrt_pos.mpr (mul_pos hK_pos hτ_pos)
  have hs_min_sq : s_min ^ 2 = K * τ := Real.sq_sqrt (by positivity)
  have hs_min_le_r₁q : s_min ≤ r₁ * (q⁻¹) ^ 2 := by
    have h1 : τ ≤ (r₁ * (q⁻¹) ^ 2) ^ 2 / K := hτ_le_η₂.trans (min_le_left _ _)
    have h2 : K * τ ≤ (r₁ * (q⁻¹) ^ 2) ^ 2 := (le_div_iff₀' hK_pos).mp h1
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  have hq2_gt_one : 1 < q ^ 2 := one_lt_pow₀ hq_gt_one (by norm_num)
  have hq2_pos : 0 < q ^ 2 := by positivity
  have hlog_q2_pos : 0 < Real.log (q ^ 2) := Real.log_pos hq2_gt_one
  have hq2_le_div : q ^ 2 ≤ r₁ / s_min := by
    rw [le_div_iff₀ hs_min_pos]
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hmul := mul_le_mul_of_nonneg_left hs_min_le_r₁q hq2_pos.le
    have hrhs : q ^ 2 * (r₁ * (q⁻¹) ^ 2) = r₁ := by field_simp
    linarith
  let x_N : ℝ := Real.log (r₁ / s_min) / Real.log (q ^ 2)
  have hx_N_ge_one : 1 ≤ x_N := by
    dsimp [x_N]
    rw [one_le_div hlog_q2_pos]
    exact Real.log_le_log hq2_pos hq2_le_div
  let N : ℕ := Nat.floor x_N
  have hN_ge_one : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx_N_ge_one)
  have hN_le_x : (N : ℝ) ≤ x_N := Nat.floor_le (by linarith)
  have hx_lt_N1 : x_N < (N : ℝ) + 1 := Nat.lt_floor_add_one x_N
  have hpow_le : q ^ (2 * N) ≤ r₁ / s_min := by
    have h1 : (N : ℝ) * Real.log (q ^ 2) ≤ Real.log (r₁ / s_min) :=
      (le_div_iff₀ hlog_q2_pos).mp hN_le_x
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_natCast_mul, Real.exp_log hq2_pos, Real.exp_log (by positivity), ← pow_mul] at h2
    exact h2
  have hdiv_lt_pow : r₁ / s_min < q ^ (2 * N) * q ^ 2 := by
    have h1 : Real.log (r₁ / s_min) < ((N : ℝ) + 1) * Real.log (q ^ 2) :=
      (div_lt_iff₀ hlog_q2_pos).mp hx_lt_N1
    have h2 := Real.exp_lt_exp.mpr h1
    have hcast : ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.exp_natCast_mul, Real.exp_log hq2_pos, Real.exp_log (by positivity),
      pow_succ] at h2
    simpa [← pow_mul] using h2
  let ρ : ℝ := r₁ * (q⁻¹) ^ (2 * N)
  have hρ_eq_div : ρ = r₁ / q ^ (2 * N) := by
    dsimp [ρ]
    rw [inv_pow, div_eq_mul_inv]
  have hρ_pos : 0 < ρ := by positivity
  have hs_min_le_ρ : s_min ≤ ρ := by
    rw [hρ_eq_div, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hs_min_pos).mp hpow_le
    linarith
  have hρ_lt_q2s : ρ < q ^ 2 * s_min := by
    rw [hρ_eq_div, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hs_min_pos).mp hdiv_lt_pow
    linarith
  have hs_min_le_δ : s_min ≤ δ / (2 * q ^ 2) := by
    have h1 : τ ≤ (δ / (2 * q ^ 2)) ^ 2 / K := hτ_le_η₂.trans (min_le_right _ _)
    have h2 : K * τ ≤ (δ / (2 * q ^ 2)) ^ 2 := (le_div_iff₀' hK_pos).mp h1
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  have hρ_lt_δ : ρ < δ := by
    have hq2_ne : q ^ 2 ≠ 0 := ne_of_gt hq2_pos
    have h1 : q ^ 2 * s_min ≤ q ^ 2 * (δ / (2 * q ^ 2)) :=
      mul_le_mul_of_nonneg_left hs_min_le_δ hq2_pos.le
    have h2 : q ^ 2 * (δ / (2 * q ^ 2)) = δ / 2 := by field_simp
    linarith
  have hdense_ρ :
      c₀ * Real.log (r₀ / ρ) ≤
        ∫ r in Icc ρ r₀, {s | H s ≤ L}.indicator (fun s => s⁻¹) r := by
    have hdist : dist ρ 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hρ_pos] using hρ_lt_δ
    exact hδ hdist hρ_pos
  obtain ⟨S, hS_mem, hS_sep, hS_card_ineq⟩ :=
    exists_separated_radii N hr₁_pos hr₁_le_r₀ hq_gt_one hc₀ hN_ge_one hdense_ρ
  have hlog_ρ_lower :
      Real.log (r₀ / (q ^ 2 * Real.sqrt K)) + (1 / 2) * Real.log (τ⁻¹) ≤ Real.log (r₀ / ρ) := by
    have hdiv_le : r₀ / (q ^ 2 * s_min) ≤ r₀ / ρ :=
      div_le_div_of_nonneg_left hr₀.le hρ_pos hρ_lt_q2s.le
    have hlog_le : Real.log (r₀ / (q ^ 2 * s_min)) ≤ Real.log (r₀ / ρ) :=
      Real.log_le_log (by positivity) hdiv_le
    have hdecomp : r₀ / (q ^ 2 * s_min) =
        (r₀ / (q ^ 2 * Real.sqrt K)) * (Real.sqrt τ)⁻¹ := by
      dsimp [s_min]
      rw [Real.sqrt_mul hK_pos.le]
      field_simp
    have hlog_eq :
        Real.log (r₀ / (q ^ 2 * s_min)) =
          Real.log (r₀ / (q ^ 2 * Real.sqrt K)) + (1 / 2) * Real.log (τ⁻¹) := by
      rw [hdecomp, Real.log_mul (by positivity) (by positivity), Real.log_inv,
        Real.log_sqrt hτ_pos.le, Real.log_inv]
      ring
    linarith
  have hlog_τ_offset :
      (r₀ - r₁) * r₁⁻¹ - c₀ * Real.log (r₀ / (q ^ 2 * Real.sqrt K)) ≤
        (c₀ / 4) * Real.log (τ⁻¹) := by
    have hexp_inv : Real.exp ((4 / c₀) * M_off) ≤ τ⁻¹ := by
      rw [Real.exp_neg] at hτ_le_exp
      exact (le_inv_comm₀ hτ_pos (Real.exp_pos _)).mp hτ_le_exp
    have hlog_inv : (4 / c₀) * M_off ≤ Real.log (τ⁻¹) := by
      have := Real.log_le_log (by positivity) hexp_inv
      rwa [Real.log_exp] at this
    have hmul := mul_le_mul_of_nonneg_left hlog_inv (show 0 ≤ c₀ / 4 by positivity)
    have hlhs : (c₀ / 4) * ((4 / c₀) * M_off) = M_off := by
      have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀
      field_simp
    have hM_ge : (r₀ - r₁) * r₁⁻¹ - c₀ * Real.log (r₀ / (q ^ 2 * Real.sqrt K)) ≤ M_off :=
      le_max_left _ _
    linarith
  have hcard_lower : (c₀ / (8 * q)) * Real.log (τ⁻¹) ≤ (S.card : ℝ) := by
    have h1 : c₀ * (Real.log (r₀ / (q ^ 2 * Real.sqrt K)) + (1 / 2) * Real.log (τ⁻¹)) ≤
        c₀ * Real.log (r₀ / ρ) :=
      mul_le_mul_of_nonneg_left hlog_ρ_lower hc₀.le
    have h2 : (c₀ / 4) * Real.log (τ⁻¹) ≤ 2 * q * (S.card : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (2 * q) by positivity)
    have hlhs : (1 / (2 * q)) * ((c₀ / 4) * Real.log (τ⁻¹)) =
        (c₀ / (8 * q)) * Real.log (τ⁻¹) := by ring
    have hrhs : (1 / (2 * q)) * (2 * q * (S.card : ℝ)) = (S.card : ℝ) := by
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      field_simp
    linarith
  have hL3_t : Integrable (fun x => ‖u t x‖ ^ 3) volume := hL3 t ht_Ico
  let A : ℝ → Set Space := fun r => annulus p (r / 2) (K * r)
  have hA_sub_B : ∀ r ∈ S, A r ⊆ B := by
    intro r hr
    have hr_le_r₁ : r ≤ r₁ := (hS_mem r hr).2.1
    have hKr_le : K * r ≤ K * r₁ := mul_le_mul_of_nonneg_left hr_le_r₁ hK_pos.le
    exact (annulus_subset_ball p (r / 2) (K * r)).trans
      ((ball_subset_ball hKr_le).trans hball_r₁_B)
  have hA_disj : Set.Pairwise (↑S) (Disjoint on A) := by
    intro r hr r' hr' hne
    rcases hS_sep r hr r' hr' hne with h1 | h2
    · exact disjoint_annulus_of_mul_le h1
    · exact (disjoint_annulus_of_mul_le h2).symm
  have hA_cube : ∀ r ∈ S, Real.exp (-(D*K)) ≤ cubeMass (u t) (A r) := by
    intro r hr
    obtain ⟨hρ_lt_r, hr_le_r₁, hHr⟩ := hS_mem r hr
    have hr_pos : 0 < r := hρ_pos.trans hρ_lt_r
    have hr_le_sqrtT : r ≤ Real.sqrt T := (hr_le_r₁.trans hr₁_le_r₀).trans hr₀T.le
    have hs_lt_r : s_min < r := hs_min_le_ρ.trans_lt hρ_lt_r
    have hKτ_le_r2 : K * τ ≤ r ^ 2 := by
      rw [← hs_min_sq]
      exact pow_le_pow_left₀ hs_min_pos.le hs_lt_r.le 2
    have ht_persist : T - r ^ 2 / K ≤ t := by
      have hdiv : τ ≤ r ^ 2 / K := (le_div_iff₀' hK_pos).mpr hKτ_le_r2
      dsimp [τ] at hdiv
      linarith
    have henergy := hpersist r hr_pos hr_le_sqrtT hHr t ht_persist ht_lt
    exact hmass _ _ _ _ _ hr_pos hK (annulus_subset_ball p (r/2) (K*r))
      hL3_t.integrableOn henergy
  let U : Set Space := ⋃ r ∈ S, A r
  have hU_sub_B : U ⊆ B := Set.iUnion₂_subset hA_sub_B
  have hU_int_eq :
      ∫ x in U, ‖u t x‖ ^ 3 = ∑ r ∈ S, cubeMass (u t) (A r) := by
    exact integral_biUnion_finset S
      (fun r _ => measurableSet_annulus p (r / 2) (K * r))
      hA_disj
      (fun _ _ => hL3_t.integrableOn)
  have hU_le_B : ∫ x in U, ‖u t x‖ ^ 3 ≤ cubeMass (u t) B := by
    unfold cubeMass
    refine setIntegral_mono_set hL3_t.integrableOn ?_ (ae_of_all _ hU_sub_B)
    exact ae_of_all _ (fun x => by positivity)
  have hsum_lower : (S.card : ℝ) * Real.exp (-(D*K)) ≤ ∑ r ∈ S, cubeMass (u t) (A r) := by
    calc
      (S.card : ℝ) * Real.exp (-(D*K))
        = ∑ _r ∈ S, Real.exp (-(D*K)) := by simp
      _ ≤ ∑ r ∈ S, cubeMass (u t) (A r) := Finset.sum_le_sum hA_cube
  calc
    c * Real.log ((T - t)⁻¹)
      = ((c₀ / (8 * q)) * Real.log (τ⁻¹)) * Real.exp (-(D*K)) := by
        dsimp [c, τ]
        ring
    _ ≤ (S.card : ℝ) * Real.exp (-(D*K)) :=
        mul_le_mul_of_nonneg_right hcard_lower (Real.exp_nonneg _)
    _ ≤ ∑ r ∈ S, cubeMass (u t) (A r) := hsum_lower
    _ = ∫ x in U, ‖u t x‖ ^ 3 := hU_int_eq.symm
    _ ≤ cubeMass (u t) B := hU_le_B


end CriticalFlow
