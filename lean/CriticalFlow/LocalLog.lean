-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Nested
public import CriticalFlow.Claims
public import CriticalFlow.Inputs.Published

@[expose] public section
noncomputable section

namespace CriticalFlow.OrliczLocal

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! # Local Orlicz blowup from the local critical velocity bound (Corollary 6.2)

We prove `LocalBound → LocalOrlicz` via:
1. Nested-cylinder iteration on `Q_k = B_{R_k}(x₀) × [t - R_k², t]` with rescaling
   scale `λ_k = d / (16 · 2^k)`, reducing to the scalar recurrence `NestedBound`.
2. Deduction of the subcritical blowup rate `‖u t y‖ ≤ K (T - t)^(-1/4)` on `B_{d/4}(x₀)`
   when `orliczBlowup` fails.
3. Shrinking-cylinder `L³` velocity and `L^(3/2)` pressure smallness on
   `(T - ρ², T) × B_ρ(x₀)`, using Calderón–Zygmund, the 3D dyadic-shell difference-kernel
   bound, and interior harmonic estimates together with `suitableTo`.
4. Parabolic rescaling onto unit cylinders of radius `ρ/2` ending in `(T - ρ²/2, T)` and
   contradiction with `singular` via `JiaSverak21` at zero drift.
-/

/-- Exact statement of `nested_bound` from `CriticalFlow.Nested`. -/
def NestedBound : Prop :=
  ∀ {x : ℕ → ℝ} {M b q : ℝ}, 0 ≤ M → 0 ≤ b → 0 ≤ q → q < 1 →
    BddAbove (Set.range x) → (∀ k : ℕ, x k ≤ M + b * k + q * x (k + 1)) →
    x 0 ≤ M / (1 - q) + b * q / (1 - q) ^ 2

theorem localLog_nested_bound : NestedBound := fun hM hb hq hq' hbd hs =>
  nested_bound hM hb hq hq' hbd hs

lemma slowLog_ge_one {s : ℝ} (hs : 0 ≤ s) : 1 ≤ slowLog s := by
  unfold slowLog
  have he1 : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hee_pos : 0 < Real.exp (Real.exp 1) := Real.exp_pos _
  have h1 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) + s := le_add_of_nonneg_right hs
  have h2 : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + s) := by
    calc
      Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp (Real.exp 1) + s) := Real.log_le_log hee_pos h1
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log (Real.exp (Real.exp 1) + s)) :=
      Real.log_le_log (Real.exp_pos 1) h2

lemma slowLog_pos {s : ℝ} (hs : 0 ≤ s) : 0 < slowLog s :=
  lt_of_lt_of_le zero_lt_one (slowLog_ge_one hs)

lemma slowLog_mono {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    slowLog s₁ ≤ slowLog s₂ := by
  unfold slowLog
  have hee_pos : 0 < Real.exp (Real.exp 1) := Real.exp_pos _
  have harg1 : 0 < Real.exp (Real.exp 1) + s₁ := by linarith
  have hlog1_pos : 0 < Real.log (Real.exp (Real.exp 1) + s₁) := by
    have hge : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + s₁) := by
      calc
        Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp (Real.exp 1) + s₁) :=
          Real.log_le_log hee_pos (le_add_of_nonneg_right hs₁)
    exact lt_of_lt_of_le (Real.exp_pos 1) hge
  exact Real.log_le_log hlog1_pos (Real.log_le_log harg1 (by linarith))

lemma doubleExp_mono_const {C₁ C₂ A : ℝ} (hC₁ : 0 < C₁) (hC : C₁ ≤ C₂) (hA : 2 ≤ A) :
    doubleExp C₁ A ≤ doubleExp C₂ A := by
  unfold doubleExp
  apply Real.exp_le_exp.mpr
  apply Real.exp_le_exp.mpr
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hpow : A ^ C₁ ≤ A ^ C₂ := Real.rpow_le_rpow_of_exponent_le hA1 hC
  have hpow_nonneg : 0 ≤ A ^ C₁ := Real.rpow_nonneg (by linarith) C₁
  exact mul_le_mul hC hpow hpow_nonneg (by linarith)

/-- Nested cylinder radii `R_k = d * (2 - 2^(-k))`. -/
def cylRad (d : ℝ) (k : ℕ) : ℝ := d * (2 - ((2 : ℝ) ^ k)⁻¹)

/-- Parabolic rescaling radius `λ_k = d * 2^(-k-4) = d / (16 * 2^k)`. -/
def radScale (d : ℝ) (k : ℕ) : ℝ := d / (16 * (2 : ℝ) ^ k)

lemma cylRad_zero (d : ℝ) : cylRad d 0 = d := by
  simp [cylRad]
  ring

lemma cylRad_ge {d : ℝ} (hd : 0 < d) (k : ℕ) : d ≤ cylRad d k := by
  unfold cylRad
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  nlinarith

lemma cylRad_lt {d : ℝ} (hd : 0 < d) (k : ℕ) : cylRad d k < 2 * d := by
  unfold cylRad
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hinv : 0 < ((2 : ℝ) ^ k)⁻¹ := inv_pos.mpr hpow
  nlinarith

lemma radScale_pos {d : ℝ} (hd : 0 < d) (k : ℕ) : 0 < radScale d k := by
  unfold radScale
  positivity

lemma cylRad_step_space {d : ℝ} (hd : 0 < d) (k : ℕ) :
    cylRad d k + 4 * radScale d k < cylRad d (k + 1) := by
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hdiff : cylRad d (k + 1) - (cylRad d k + 4 * radScale d k) =
      d / (4 * (2 : ℝ) ^ k) := by
    unfold cylRad radScale
    rw [pow_succ']
    field_simp [hpow]
    ring
  have hpos : 0 < d / (4 * (2 : ℝ) ^ k) := by positivity
  linarith

lemma cylRad_step_time {d : ℝ} (hd : 0 < d) (k : ℕ) :
    4 * (radScale d k) ^ 2 ≤ (cylRad d (k + 1)) ^ 2 - (cylRad d k) ^ 2 := by
  have hpow_pos : 0 < (2 : ℝ) ^ k := by positivity
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpow_ne : (2 : ℝ) ^ k ≠ 0 := hpow_pos.ne'
  have hdiff_rad : cylRad d (k + 1) - cylRad d k = d / (2 * (2 : ℝ) ^ k) := by
    unfold cylRad
    rw [pow_succ']
    field_simp [hpow_ne]
    ring
  have hsum_rad : 2 * d ≤ cylRad d (k + 1) + cylRad d k := by
    linarith [cylRad_ge hd (k + 1), cylRad_ge hd k]
  have hsq_lower : d ^ 2 / (2 : ℝ) ^ k ≤ (cylRad d (k + 1)) ^ 2 - (cylRad d k) ^ 2 := by
    have h1 : (cylRad d (k + 1)) ^ 2 - (cylRad d k) ^ 2 =
        (cylRad d (k + 1) - cylRad d k) * (cylRad d (k + 1) + cylRad d k) := by ring
    rw [h1, hdiff_rad]
    calc
      d ^ 2 / (2 : ℝ) ^ k = (d / (2 * (2 : ℝ) ^ k)) * (2 * d) := by
        field_simp [hpow_ne]
      _ ≤ (d / (2 * (2 : ℝ) ^ k)) * (cylRad d (k + 1) + cylRad d k) :=
        mul_le_mul_of_nonneg_left hsum_rad (by positivity)
  have hrad_sq : 4 * (radScale d k) ^ 2 ≤ d ^ 2 / (2 : ℝ) ^ k := by
    unfold radScale
    have hle : (2 : ℝ) ^ k ≤ 64 * ((2 : ℝ) ^ k) ^ 2 := by nlinarith
    rw [div_pow]
    have h2 : 4 * (d ^ 2 / (16 * (2 : ℝ) ^ k) ^ 2) = d ^ 2 / (64 * ((2 : ℝ) ^ k) ^ 2) := by
      field_simp [hpow_ne]; ring
    rw [h2]
    exact div_le_div_of_nonneg_left (sq_nonneg d) hpow_pos hle
  exact le_trans hrad_sq hsq_lower

/-- Growth bound `Λ(λ_k⁻¹ * exp(exp(D * A^D))) ≤ C_* * 2^k * A^D` on the rescaled speed. -/
lemma slowLog_rescaled_doubleExp_le {d D A : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hD : 2 ≤ D) (hA : 2 ≤ A) (k : ℕ) :
    slowLog ((radScale d k)⁻¹ * doubleExp D A) ≤
      (2 * D * (2 * Real.log (32 / d) + 2)) * (2 : ℝ) ^ k * A ^ D := by
  unfold slowLog doubleExp radScale
  have hpow_pos : 0 < (2 : ℝ) ^ k := by positivity
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hDAD : 8 ≤ D * A ^ D := by
    have hAD : (4 : ℝ) ≤ A ^ D := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ A ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hA (by norm_num)
        _ ≤ A ^ D := Real.rpow_le_rpow_of_exponent_le (by linarith) hD
    nlinarith
  let Z : ℝ := Real.exp (D * A ^ D)
  have hZ_ge : 1 ≤ Z := by
    have : 0 ≤ D * A ^ D := by linarith
    exact Real.one_le_exp this
  have he1_le : Real.exp 1 ≤ 8 := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  have hee_le_expZ : Real.exp (Real.exp 1) ≤ Real.exp Z := by
    apply Real.exp_le_exp.mpr
    have h8_le_Z : (8 : ℝ) ≤ Z := by
      have : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      exact le_trans this (Real.exp_le_exp.mpr hDAD)
    linarith
  have hinv_eq : (d / (16 * (2 : ℝ) ^ k))⁻¹ = 16 * (2 : ℝ) ^ k / d := by
    field_simp
  rw [hinv_eq]
  have hscale_ge1 : 1 ≤ 16 * (2 : ℝ) ^ k / d := by
    rw [le_div_iff₀ hd]
    nlinarith
  have hsum1 : Real.exp (Real.exp 1) + 16 * (2 : ℝ) ^ k / d * Real.exp Z ≤
      (32 * (2 : ℝ) ^ k / d) * Real.exp Z := by
    have h1 : Real.exp (Real.exp 1) ≤ 16 * (2 : ℝ) ^ k / d * Real.exp Z := by
      calc
        Real.exp (Real.exp 1) ≤ 1 * Real.exp Z := by simpa using hee_le_expZ
        _ ≤ 16 * (2 : ℝ) ^ k / d * Real.exp Z :=
          mul_le_mul_of_nonneg_right hscale_ge1 (Real.exp_pos Z).le
    have h2 : 16 * (2 : ℝ) ^ k / d * Real.exp Z + 16 * (2 : ℝ) ^ k / d * Real.exp Z =
        (32 * (2 : ℝ) ^ k / d) * Real.exp Z := by ring
    linarith
  have hlog1 : Real.log (Real.exp (Real.exp 1) + 16 * (2 : ℝ) ^ k / d * Real.exp Z) ≤
      Real.log (32 / d) + (k : ℝ) * Real.log 2 + Z := by
    have hpos_lhs : 0 < Real.exp (Real.exp 1) + 16 * (2 : ℝ) ^ k / d * Real.exp Z := by
      positivity
    calc
      Real.log (Real.exp (Real.exp 1) + 16 * (2 : ℝ) ^ k / d * Real.exp Z)
          ≤ Real.log ((32 * (2 : ℝ) ^ k / d) * Real.exp Z) :=
        Real.log_le_log hpos_lhs hsum1
      _ = Real.log (32 * (2 : ℝ) ^ k / d) + Real.log (Real.exp Z) :=
        Real.log_mul (by positivity) (Real.exp_pos Z).ne'
      _ = Real.log ((32 / d) * (2 : ℝ) ^ k) + Z := by
        rw [Real.log_exp]
        congr 2
        ring
      _ = Real.log (32 / d) + Real.log ((2 : ℝ) ^ k) + Z := by
        rw [Real.log_mul (by positivity) hpow_pos.ne']
      _ = Real.log (32 / d) + (k : ℝ) * Real.log 2 + Z := by
        rw [Real.log_pow]
  let a_k : ℝ := Real.log (32 / d) + (k : ℝ) * Real.log 2
  have hlog32d : 1 ≤ Real.log (32 / d) := by
    have he_lt : Real.exp 1 ≤ 32 / d := by
      rw [le_div_iff₀ hd]
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (32 / d) := Real.log_le_log (Real.exp_pos 1) he_lt
  have hak_ge1 : 1 ≤ a_k := by
    dsimp [a_k]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hsum2 : a_k + Z ≤ 2 * a_k * Z := by nlinarith
  have hlog_lhs_pos :
      0 < Real.log (Real.exp (Real.exp 1) + 16 * (2 : ℝ) ^ k / d * Real.exp Z) := by
    have hge : Real.exp 1 ≤
        Real.log (Real.exp (Real.exp 1) + 16 * (2 : ℝ) ^ k / d * Real.exp Z) := by
      calc
        Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp (Real.exp 1) + 16 * (2 : ℝ) ^ k / d * Real.exp Z) :=
          Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (by positivity))
    exact lt_of_lt_of_le (Real.exp_pos 1) hge
  have hlog2_step : Real.log (a_k + Z) ≤ 2 * a_k + D * A ^ D := by
    calc
      Real.log (a_k + Z) ≤ Real.log (2 * a_k * Z) :=
        Real.log_le_log (by linarith) hsum2
      _ = Real.log (2 * a_k) + Real.log Z :=
        Real.log_mul (by positivity) (by positivity)
      _ = Real.log (2 * a_k) + D * A ^ D := by
        dsimp [Z]; rw [Real.log_exp]
      _ ≤ 2 * a_k + D * A ^ D := by
        have hak_pos : 0 < 2 * a_k := by linarith
        have hle_exp : 2 * a_k ≤ Real.exp (2 * a_k) := by
          linarith [Real.add_one_le_exp (2 * a_k)]
        have hlog_self : Real.log (2 * a_k) ≤ 2 * a_k := by
          calc
            Real.log (2 * a_k) ≤ Real.log (Real.exp (2 * a_k)) :=
              Real.log_le_log hak_pos hle_exp
            _ = 2 * a_k := Real.log_exp (2 * a_k)
        linarith
  have hk_le_pow_all : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      rw [pow_succ']
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
  have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := hk_le_pow_all k
  have h2ak_le : 2 * a_k ≤ (2 * Real.log (32 / d) + 2) * (2 : ℝ) ^ k := by
    dsimp [a_k]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2_le_e
        _ = 1 := Real.log_exp 1
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hk_prod : (k : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ k := by
      calc
        (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg k)
        _ = (k : ℝ) := mul_one _
        _ ≤ (2 : ℝ) ^ k := hk_le_pow
    nlinarith
  let X : ℝ := (2 * Real.log (32 / d) + 2) * (2 : ℝ) ^ k
  have hX_ge1 : 1 ≤ X := by
    dsimp [X]; nlinarith
  have hfinal : 2 * a_k + D * A ^ D ≤ (2 * D * (2 * Real.log (32 / d) + 2)) * (2 : ℝ) ^ k * A ^ D := by
    calc
      2 * a_k + D * A ^ D ≤ X + D * A ^ D := by linarith
      _ ≤ 2 * X * (D * A ^ D) := by nlinarith
      _ = (2 * D * (2 * Real.log (32 / d) + 2)) * (2 : ℝ) ^ k * A ^ D := by
        dsimp [X]; ring
  calc
    Real.log (Real.log (Real.exp (Real.exp 1) + 16 * (2 : ℝ) ^ k / d * Real.exp Z))
        ≤ Real.log (a_k + Z) := Real.log_le_log hlog_lhs_pos hlog1
    _ ≤ 2 * a_k + D * A ^ D := hlog2_step
    _ ≤ (2 * D * (2 * Real.log (32 / d) + 2)) * (2 : ℝ) ^ k * A ^ D := hfinal

/-- Late-time power bound: if `A ≤ C₂ * Λ(s⁻¹)^(1 / (5 * D))`, then for sufficiently small
`s > 0` we have `doubleExp D A ≤ s^(-1/4)`. -/
lemma doubleExp_le_inv_rpow_quarter (D C₂ : ℝ) (hD : 2 ≤ D) (hC₂ : 1 ≤ C₂) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ s A : ℝ, 0 < s → s ≤ δ₁ → 2 ≤ A →
      A ≤ C₂ * slowLog (s⁻¹) ^ ((1 : ℝ) / (5 * D)) →
      doubleExp D A ≤ s ^ (-(1 / 4 : ℝ)) := by
  let c : ℝ := D * C₂ ^ D
  have hc_pos : 0 < c := by
    dsimp [c]
    have : 0 < C₂ ^ D := Real.rpow_pos_of_pos (by linarith) D
    positivity
  let M_thr : ℝ := max (2 * Real.exp (Real.exp 1)) (Real.exp (Real.exp ((c + Real.log 8) ^ 2)))
  have hM_pos : 0 < M_thr := lt_max_of_lt_left (by positivity)
  refine ⟨M_thr⁻¹, inv_pos.mpr hM_pos, ?_⟩
  intro s A hs_pos hs_le hA_ge hA_le
  have hS_ge : M_thr ≤ s⁻¹ := by
    rw [← inv_inv M_thr]
    exact inv_anti₀ hs_pos hs_le
  have hS_ge1 : 2 * Real.exp (Real.exp 1) ≤ s⁻¹ := le_trans (le_max_left _ _) hS_ge
  have hS_ge2 : Real.exp (Real.exp ((c + Real.log 8) ^ 2)) ≤ s⁻¹ :=
    le_trans (le_max_right _ _) hS_ge
  have hS_gt2 : (2 : ℝ) ≤ s⁻¹ := by
    have : (1 : ℝ) ≤ Real.exp (Real.exp 1) := Real.one_le_exp (Real.exp_pos 1).le
    linarith
  let L : ℝ := slowLog (s⁻¹)
  have hL_ge1 : 1 ≤ L := slowLog_ge_one (inv_nonneg.mpr hs_pos.le)
  have hL_ge_sq : (c + Real.log 8) ^ 2 ≤ L := by
    dsimp [L, slowLog]
    have h1 : Real.exp (Real.exp ((c + Real.log 8) ^ 2)) ≤ Real.exp (Real.exp 1) + s⁻¹ := by
      have : 0 ≤ Real.exp (Real.exp 1) := (Real.exp_pos _).le
      linarith
    have h2 : Real.exp ((c + Real.log 8) ^ 2) ≤ Real.log (Real.exp (Real.exp 1) + s⁻¹) := by
      calc
        Real.exp ((c + Real.log 8) ^ 2)
            = Real.log (Real.exp (Real.exp ((c + Real.log 8) ^ 2))) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp (Real.exp 1) + s⁻¹) :=
          Real.log_le_log (Real.exp_pos _) h1
    calc
      (c + Real.log 8) ^ 2 = Real.log (Real.exp ((c + Real.log 8) ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log (Real.exp (Real.exp 1) + s⁻¹)) :=
        Real.log_le_log (Real.exp_pos _) h2
  have hlog8_ge1 : 1 ≤ Real.log 8 := by
    have : Real.exp 1 ≤ 8 := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 8 := Real.log_le_log (Real.exp_pos 1) this
  have hsqrtL_ge : c + Real.log 8 ≤ Real.sqrt L := by
    have hnn : 0 ≤ c + Real.log 8 := by linarith
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hL_ge_sq
  have hL_rpow_le_sqrt : L ^ ((1 : ℝ) / 5) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
  have hDAD_le : D * A ^ D ≤ c * L ^ ((1 : ℝ) / 5) := by
    have hAD : A ^ D ≤ (C₂ * L ^ ((1 : ℝ) / (5 * D))) ^ D :=
      Real.rpow_le_rpow (by linarith) hA_le (by linarith)
    have hmul_rpow :
        (C₂ * L ^ ((1 : ℝ) / (5 * D))) ^ D = C₂ ^ D * L ^ ((1 : ℝ) / 5) := by
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)]
      have hD_ne : D ≠ 0 := by linarith
      have hexp : 1 / (5 * D) * D = (1 : ℝ) / 5 := by field_simp [hD_ne]
      rw [hexp]
    rw [hmul_rpow] at hAD
    dsimp [c]
    nlinarith
  have hcL_le : c * L ^ ((1 : ℝ) / 5) ≤ L - Real.log 8 := by
    have hsq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt (by linarith)
    have hsqrt_ge1 : 1 ≤ Real.sqrt L := by linarith
    have hprod : Real.log 8 ≤ Real.sqrt L * (Real.sqrt L - c) := by
      have hsub : Real.log 8 ≤ Real.sqrt L - c := by linarith
      nlinarith
    nlinarith
  have hexp1 : Real.exp (D * A ^ D) ≤ (1 / 8 : ℝ) * Real.log (Real.exp (Real.exp 1) + s⁻¹) := by
    have h1 : D * A ^ D ≤ L - Real.log 8 := le_trans hDAD_le hcL_le
    calc
      Real.exp (D * A ^ D) ≤ Real.exp (L - Real.log 8) := Real.exp_le_exp.mpr h1
      _ = Real.exp L / Real.exp (Real.log 8) := Real.exp_sub L (Real.log 8)
      _ = Real.exp L / 8 := by rw [Real.exp_log (by norm_num)]
      _ = (1 / 8 : ℝ) * Real.log (Real.exp (Real.exp 1) + s⁻¹) := by
        dsimp [L, slowLog]
        have hpos : 0 < Real.log (Real.exp (Real.exp 1) + s⁻¹) := by
          have hge : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + s⁻¹) := by
            calc
              Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
              _ ≤ Real.log (Real.exp (Real.exp 1) + s⁻¹) :=
                Real.log_le_log (Real.exp_pos _) (by linarith)
          exact lt_of_lt_of_le (Real.exp_pos 1) hge
        rw [Real.exp_log hpos]
        ring
  have hsum_sq : Real.exp (Real.exp 1) + s⁻¹ ≤ (s⁻¹) ^ 2 := by
    nlinarith
  have hlog_quarter :
      (1 / 8 : ℝ) * Real.log (Real.exp (Real.exp 1) + s⁻¹) ≤ Real.log (s ^ (-(1 / 4 : ℝ))) := by
    have hpos_sum : 0 < Real.exp (Real.exp 1) + s⁻¹ := by positivity
    have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    calc
      (1 / 8 : ℝ) * Real.log (Real.exp (Real.exp 1) + s⁻¹)
          ≤ (1 / 8 : ℝ) * Real.log ((s⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hpos_sum hsum_sq) (by norm_num)
      _ = (1 / 8 : ℝ) * (2 * Real.log (s⁻¹)) := by rw [Real.log_pow]; norm_num
      _ = (-(1 / 4 : ℝ)) * Real.log s := by
        rw [Real.log_inv]
        ring
      _ = Real.log (s ^ (-(1 / 4 : ℝ))) := (Real.log_rpow hs_pos (-(1 / 4 : ℝ))).symm
  unfold doubleExp
  calc
    Real.exp (Real.exp (D * A ^ D))
        ≤ Real.exp (Real.log (s ^ (-(1 / 4 : ℝ)))) :=
      Real.exp_le_exp.mpr (le_trans hexp1 hlog_quarter)
    _ = s ^ (-(1 / 4 : ℝ)) := Real.exp_log (Real.rpow_pos_of_pos hs_pos _)

lemma continuousOn_slowLog : ContinuousOn slowLog (Ici 0) := by
  unfold slowLog
  intro s hs
  have hs_nn : 0 ≤ s := hs
  have h1 : Real.exp (Real.exp 1) + s ≠ 0 := by positivity
  have h2 : Real.log (Real.exp (Real.exp 1) + s) ≠ 0 := by
    have hge : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + s) := by
      calc
        Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp (Real.exp 1) + s) :=
          Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hs_nn)
    exact (lt_of_lt_of_le (Real.exp_pos 1) hge).ne'
  have hc1 : ContinuousAt (fun x : ℝ => Real.exp (Real.exp 1) + x) s :=
    (continuous_const.add continuous_id).continuousAt
  have hc2 : ContinuousAt (fun x : ℝ => Real.log (Real.exp (Real.exp 1) + x)) s :=
    ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => Real.exp (Real.exp 1) + x)
      (Real.continuousAt_log h1) hc1
  exact (ContinuousAt.comp (g := Real.log)
    (f := fun x : ℝ => Real.log (Real.exp (Real.exp 1) + x))
    (Real.continuousAt_log h2) hc2).continuousWithinAt

/-! ## Nested-cylinder iteration and subcritical `(T - t)^(-1/4)` velocity bound -/

/-- If `orliczBlowup u B T (1/(2D)) (1/(2D))` fails near an interior point `x₀ ∈ Ω`,
the nested-cylinder iteration of `LocalBound` yields a neighbourhood `ball x₀ (d/4)` and
a late-time window `(T - σ₀, T)` on which `‖u t y‖ ≤ K_u * (T - t)^(-1/4)`. -/
theorem subcritical_rate_of_not_orliczBlowup
    (hNested : NestedBound)
    {D : ℝ} (hD : 2 ≤ D)
    (hBound : ∀ (r A : ℝ), 0 < r → 2 ≤ A →
      ∀ (u : Velocity) (p : Pressure) (x : Space) (t : ℝ), localFlow u p x t r →
      critical u (ball x (4 * r)) (Icc (t - 4 * r ^ 2) t) A →
      ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ ball x r, r * ‖u s y‖ ≤ doubleExp D A)
    {Ω : Set Space} (hΩ : IsOpen Ω) {T τ : ℝ} (hτ : 0 < τ)
    {u : Velocity} {p : Pressure} (hSol : Solution u p Ω (Ioo (T - τ) T))
    {x₀ : Space} {B : Set Space} (hB_nhds : B ∈ 𝓝 x₀) (hB_sub : B ⊆ Ω)
    (hNotBlowup : ¬ orliczBlowup u B T (1 / (2 * D)) (1 / (2 * D))) :
    ∃ (d σ₀ K_u : ℝ), 0 < d ∧ d < 1 ∧ closedBall x₀ (2 * d) ⊆ Ω ∧
      0 < σ₀ ∧ σ₀ < τ ∧ σ₀ ≤ d ^ 2 ∧ 0 < K_u ∧
      ∀ t ∈ Ioo (T - σ₀) T, ∀ y ∈ ball x₀ (d / 4),
        ‖u t y‖ ≤ K_u * (T - t) ^ (-(1 / 4 : ℝ)) := by
  let θ : ℝ := 1 / (2 * D)
  let β : ℝ := 1 / (2 * D)
  have hD_pos : 0 < D := by linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hβ_pos : 0 < β := hθ_pos
  have hNot : ¬ (∀ M δ : ℝ, 0 < δ → ∃ t ∈ Ioo (T - δ) T,
      ENNReal.ofReal (M * slowLog ((T - t)⁻¹) ^ β) <
        ∫⁻ x in B, ENNReal.ofReal (‖u t x‖ ^ 3 / slowLog ‖u t x‖ ^ θ)) := hNotBlowup
  push Not at hNot
  rcases hNot with ⟨M₀, δ₀, hδ₀, hOrlicz_raw⟩
  let M₁ : ℝ := max M₀ 1
  have hM₁_ge1 : 1 ≤ M₁ := le_max_right M₀ 1
  have hOrlicz : ∀ s ∈ Ioo (T - δ₀) T,
      (∫⁻ x in B, ENNReal.ofReal (‖u s x‖ ^ 3 / slowLog ‖u s x‖ ^ θ)) ≤
        ENNReal.ofReal (M₁ * slowLog ((T - s)⁻¹) ^ β) := by
    intro s hs
    have hs_pos : 0 < T - s := sub_pos.mpr hs.2
    have hpow_pos : 0 < slowLog ((T - s)⁻¹) ^ β :=
      Real.rpow_pos_of_pos (slowLog_pos (inv_nonneg.mpr hs_pos.le)) β
    have hle : M₀ * slowLog ((T - s)⁻¹) ^ β ≤ M₁ * slowLog ((T - s)⁻¹) ^ β :=
      mul_le_mul_of_nonneg_right (le_max_left M₀ 1) hpow_pos.le
    exact le_trans (hOrlicz_raw s hs) (ENNReal.ofReal_le_ofReal hle)
  rcases Metric.mem_nhds_iff.mp hB_nhds with ⟨r_B, hr_B_pos, hr_B_sub⟩
  let τ₁ : ℝ := min τ δ₀
  have hτ₁_pos : 0 < τ₁ := lt_min hτ hδ₀
  let d : ℝ := min (1 / 2) (min (r_B / 4) (Real.sqrt (τ₁ / 7)))
  have hd_pos : 0 < d := by
    refine lt_min (by norm_num) (lt_min (by positivity) ?_)
    exact Real.sqrt_pos.mpr (by positivity)
  have hd_lt1 : d < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hd_rB : 3 * d < r_B := by
    have : d ≤ r_B / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hd_sq_τ₁ : 6 * d ^ 2 < τ₁ := by
    have hd_le_sqrt : d ≤ Real.sqrt (τ₁ / 7) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hsq : d ^ 2 ≤ τ₁ / 7 := by
      calc
        d ^ 2 ≤ (Real.sqrt (τ₁ / 7)) ^ 2 :=
          pow_le_pow_left₀ hd_pos.le hd_le_sqrt 2
        _ = τ₁ / 7 := Real.sq_sqrt (by positivity)
    linarith
  have hd_sq_τ : 6 * d ^ 2 < τ := lt_of_lt_of_le hd_sq_τ₁ (min_le_left _ _)
  have hd_sq_δ₀ : 6 * d ^ 2 < δ₀ := lt_of_lt_of_le hd_sq_τ₁ (min_le_right _ _)
  have hcb2d_B : closedBall x₀ (2 * d) ⊆ B := by
    refine Subset.trans ?_ hr_B_sub
    intro y hy
    rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)
  have hcb2d_Ω : closedBall x₀ (2 * d) ⊆ Ω := Subset.trans hcb2d_B hB_sub
  -- Constants independent of `t ∈ (T - d^2, T)` and `k : ℕ`:
  let C_star : ℝ := 2 * D * (2 * Real.log (32 / d) + 2)
  have hlog32d_pos : 0 < Real.log (32 / d) := by
    apply Real.log_pos
    rw [one_lt_div hd_pos]
    linarith
  have hC_star_ge1 : 1 ≤ C_star := by
    dsimp [C_star]; nlinarith
  let C_step : ℝ := 8 + C_star ^ θ * M₁
  have hC_step_ge1 : 1 ≤ C_step := by
    dsimp [C_step]
    have : 0 ≤ C_star ^ θ * M₁ := by positivity
    linarith
  let b_rec : ℝ := θ * Real.log 2 / 3
  let q_rec : ℝ := D * θ / 3
  have hq_eq : q_rec = (1 / 6 : ℝ) := by
    dsimp [q_rec, θ]
    field_simp [hD_pos.ne']
    ring
  let K_b : ℝ := b_rec * q_rec / (1 - q_rec) ^ 2
  let C_iter : ℝ := Real.exp K_b * C_step ^ ((2 : ℝ) / 5)
  have hC_iter_ge1 : 1 ≤ C_iter := by
    dsimp [C_iter]
    have hKb_nn : 0 ≤ K_b := by
      dsimp [K_b, b_rec]
      rw [hq_eq]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    have h1 : 1 ≤ Real.exp K_b := Real.one_le_exp hKb_nn
    have h2 : 1 ≤ C_step ^ ((2 : ℝ) / 5) :=
      Real.one_le_rpow hC_step_ge1 (by norm_num)
    nlinarith
  -- Step 1: For every `t ∈ Ioo (T - d^2) T`, establish `critical u (ball x₀ d) (Icc (t - d^2) t) A₀`
  -- with `A₀ ≤ C_iter * slowLog ((T - t)⁻¹) ^ (1 / (5 * D))`.
  have hA0_bound : ∀ t ∈ Ioo (T - d ^ 2) T,
      ∃ A₀ : ℝ, 2 ≤ A₀ ∧
        A₀ ≤ C_iter * slowLog ((T - t)⁻¹) ^ ((1 : ℝ) / (5 * D)) ∧
        critical u (ball x₀ d) (Icc (t - d ^ 2) t) A₀ := by
    intro t ht
    have ht_lo : T - d ^ 2 < t := ht.1
    have ht_hi : t < T := ht.2
    have h5d_le_t : T - 5 * d ^ 2 ≤ t := by nlinarith
    have hI5_sub_I : Icc (T - 5 * d ^ 2) t ⊆ Ioo (T - τ) T := by
      intro σ hσ
      exact ⟨by linarith [hσ.1], lt_of_le_of_lt hσ.2 ht_hi⟩
    have hI5_sub_δ₀ : Icc (T - 5 * d ^ 2) t ⊆ Ioo (T - δ₀) T := by
      intro σ hσ
      exact ⟨by linarith [hσ.1], lt_of_le_of_lt hσ.2 ht_hi⟩
    -- Smoothness gives continuity and uniform bound on `K_t = [T - 5d², t] × closedBall x₀ (2d)`
    let K_t : Set (ℝ × Space) := Icc (T - 5 * d ^ 2) t ×ˢ closedBall x₀ (2 * d)
    have hKt_compact : IsCompact K_t := isCompact_Icc.prod (isCompact_closedBall x₀ (2 * d))
    have hKt_sub : K_t ⊆ Ioo (T - τ) T ×ˢ Ω := prod_mono hI5_sub_I hcb2d_Ω
    have hu_cont_Kt : ContinuousOn (Function.uncurry u) K_t :=
      hSol.velocity.continuousOn.mono hKt_sub
    rcases hKt_compact.exists_bound_of_continuousOn hu_cont_Kt with ⟨U_t, hU_t⟩
    let M_t : ℝ := max U_t 0
    have hM_t_nn : 0 ≤ M_t := le_max_right U_t 0
    have hu_slice_cont : ∀ σ ∈ Icc (T - 5 * d ^ 2) t,
        ContinuousOn (u σ) (closedBall x₀ (2 * d)) := by
      intro σ hσ
      have hmk : Continuous (fun z : Space => (σ, z)) := continuous_const.prodMk continuous_id
      exact hu_cont_Kt.comp hmk.continuousOn (fun z hz => ⟨hσ, hz⟩)
    have hu_slice_int : ∀ σ ∈ Icc (T - 5 * d ^ 2) t, ∀ S : Set Space,
        S ⊆ closedBall x₀ (2 * d) → IntegrableOn (fun z => ‖u σ z‖ ^ 3) S volume := by
      intro σ hσ S hS
      have hc : ContinuousOn (fun z => ‖u σ z‖ ^ 3) (closedBall x₀ (2 * d)) :=
        ((hu_slice_cont σ hσ).norm).pow 3
      exact (hc.integrableOn_compact (isCompact_closedBall x₀ (2 * d))).mono_set hS
    let V_t : ℝ := ∫ _z in closedBall x₀ (2 * d), M_t ^ 3
    have hcube_le_Vt : ∀ σ ∈ Icc (T - 5 * d ^ 2) t, ∀ S : Set Space,
        MeasurableSet S → S ⊆ closedBall x₀ (2 * d) →
        0 ≤ cubeMass (u σ) S ∧ cubeMass (u σ) S ≤ V_t := by
      intro σ hσ S hS_meas hS_sub
      unfold cubeMass
      have hnn : 0 ≤ ∫ z in S, ‖u σ z‖ ^ 3 :=
        setIntegral_nonneg hS_meas (fun z _ => by positivity)
      have hint_cb := hu_slice_int σ hσ (closedBall x₀ (2 * d)) Subset.rfl
      have hmono1 : (∫ z in S, ‖u σ z‖ ^ 3) ≤ ∫ z in closedBall x₀ (2 * d), ‖u σ z‖ ^ 3 :=
        setIntegral_mono_set hint_cb (Eventually.of_forall (fun z => by positivity))
          (Eventually.of_forall hS_sub)
      have hconst_int : IntegrableOn (fun _ : Space => M_t ^ 3) (closedBall x₀ (2 * d)) volume :=
        continuousOn_const.integrableOn_compact (isCompact_closedBall x₀ (2 * d))
      have hmono2 : (∫ z in closedBall x₀ (2 * d), ‖u σ z‖ ^ 3) ≤ V_t := by
        refine setIntegral_mono_on hint_cb hconst_int measurableSet_closedBall (fun z hz => ?_)
        have h1 : ‖u σ z‖ ≤ M_t :=
          le_trans (hU_t (σ, z) ⟨hσ, hz⟩) (le_max_left U_t 0)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 3
      exact ⟨hnn, le_trans hmono1 hmono2⟩
    have hIk_sub : ∀ k : ℕ, Icc (t - (cylRad d k) ^ 2) t ⊆ Icc (T - 5 * d ^ 2) t := by
      intro k σ hσ
      have hRk : cylRad d k < 2 * d := cylRad_lt hd_pos k
      have hRk_pos : 0 < cylRad d k := lt_of_lt_of_le hd_pos (cylRad_ge hd_pos k)
      have hRk_sq : (cylRad d k) ^ 2 < 4 * d ^ 2 := by nlinarith
      exact ⟨by linarith [hσ.1], hσ.2⟩
    have hBk_sub_cb : ∀ k : ℕ, ball x₀ (cylRad d k) ⊆ closedBall x₀ (2 * d) := by
      intro k y hy
      rw [mem_closedBall]
      exact le_of_lt (lt_trans (mem_ball.mp hy) (cylRad_lt hd_pos k))
    -- Define `E_k` and `A_k = (8 + E_k)^(1/3)`
    let S_img : ℕ → Set ℝ := fun k =>
      (fun σ => cubeMass (u σ) (ball x₀ (cylRad d k))) '' Icc (t - (cylRad d k) ^ 2) t
    have hS_ne : ∀ k : ℕ, (S_img k).Nonempty := by
      intro k
      refine ⟨cubeMass (u t) (ball x₀ (cylRad d k)), t, ?_, rfl⟩
      exact ⟨by nlinarith [sq_nonneg (cylRad d k)], le_rfl⟩
    have hS_bdd : ∀ k : ℕ, BddAbove (S_img k) := by
      intro k
      refine ⟨V_t, ?_⟩
      rintro _ ⟨σ, hσ, rfl⟩
      exact (hcube_le_Vt σ (hIk_sub k hσ) _ measurableSet_ball (hBk_sub_cb k)).2
    let E_seq : ℕ → ℝ := fun k => sSup (S_img k)
    let A_seq : ℕ → ℝ := fun k => (8 + E_seq k) ^ ((1 : ℝ) / 3)
    have hE_nn : ∀ k : ℕ, 0 ≤ E_seq k := by
      intro k
      have ht_mem : t ∈ Icc (t - (cylRad d k) ^ 2) t :=
        ⟨by nlinarith [sq_nonneg (cylRad d k)], le_rfl⟩
      have h0 : 0 ≤ cubeMass (u t) (ball x₀ (cylRad d k)) :=
        (hcube_le_Vt t (hIk_sub k ht_mem) _ measurableSet_ball (hBk_sub_cb k)).1
      exact le_trans h0 (le_csSup (hS_bdd k) ⟨t, ht_mem, rfl⟩)
    have hE_le_Vt : ∀ k : ℕ, E_seq k ≤ V_t := by
      intro k
      refine csSup_le (hS_ne k) ?_
      rintro _ ⟨σ, hσ, rfl⟩
      exact (hcube_le_Vt σ (hIk_sub k hσ) _ measurableSet_ball (hBk_sub_cb k)).2
    have hA_ge2 : ∀ k : ℕ, 2 ≤ A_seq k := by
      intro k
      dsimp [A_seq]
      have h2_eq : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h2_eq]
      exact Real.rpow_le_rpow (by norm_num) (by linarith [hE_nn k]) (by norm_num)
    have hA_cube : ∀ k : ℕ, (A_seq k) ^ 3 = 8 + E_seq k := by
      intro k
      dsimp [A_seq]
      have hnn : 0 ≤ 8 + E_seq k := by linarith [hE_nn k]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    have hA_crit : ∀ k : ℕ,
        critical u (ball x₀ (cylRad d k)) (Icc (t - (cylRad d k) ^ 2) t) (A_seq k) := by
      intro k σ hσ
      refine ⟨hu_slice_int σ (hIk_sub k hσ) _ (hBk_sub_cb k), ?_⟩
      rw [hA_cube k]
      have hle_E : cubeMass (u σ) (ball x₀ (cylRad d k)) ≤ E_seq k :=
        le_csSup (hS_bdd k) ⟨σ, hσ, rfl⟩
      linarith
    -- Pointwise speed bound on `Q_k` via `LocalBound` at scale `λ_k = radScale d k`
    have hu_sup_Qk : ∀ k : ℕ, ∀ s ∈ Icc (t - (cylRad d k) ^ 2) t,
        ∀ y ∈ ball x₀ (cylRad d k),
          ‖u s y‖ ≤ (radScale d k)⁻¹ * doubleExp D (A_seq (k + 1)) := by
      intro k s hs y hy
      let r_k : ℝ := radScale d k
      have hrk_pos : 0 < r_k := radScale_pos hd_pos k
      have hball_sub : closedBall y (4 * r_k) ⊆ ball x₀ (cylRad d (k + 1)) := by
        intro z hz
        rw [mem_ball]
        have h1 : dist z y ≤ 4 * r_k := mem_closedBall.mp hz
        have h2 : dist y x₀ < cylRad d k := mem_ball.mp hy
        have h3 : cylRad d k + 4 * r_k < cylRad d (k + 1) := cylRad_step_space hd_pos k
        exact lt_of_le_of_lt (dist_triangle z y x₀) (by linarith)
      have htime_sub : Icc (s - 4 * r_k ^ 2) s ⊆ Icc (t - (cylRad d (k + 1)) ^ 2) t := by
        intro σ hσ
        have hstep_t := cylRad_step_time hd_pos k
        exact ⟨by linarith [hs.1, hσ.1], le_trans hσ.2 hs.2⟩
      have hlocFlow : localFlow u p y s r_k := by
        refine ⟨Ω, Ioo (T - τ) T, hΩ, isOpen_Ioo, ?_, ?_, hSol⟩
        · exact Subset.trans hball_sub (Subset.trans (hBk_sub_cb (k + 1)) hcb2d_Ω)
        · exact Subset.trans htime_sub (Subset.trans (hIk_sub (k + 1)) hI5_sub_I)
      have hcrit_sub : critical u (ball y (4 * r_k)) (Icc (s - 4 * r_k ^ 2) s) (A_seq (k + 1)) := by
        intro σ hσ
        have hσ_next := htime_sub hσ
        have hball_open_sub : ball y (4 * r_k) ⊆ ball x₀ (cylRad d (k + 1)) :=
          Subset.trans ball_subset_closedBall hball_sub
        refine ⟨hu_slice_int σ (hIk_sub (k + 1) hσ_next) _
          (Subset.trans hball_open_sub (hBk_sub_cb (k + 1))), ?_⟩
        have hmono : cubeMass (u σ) (ball y (4 * r_k)) ≤
            cubeMass (u σ) (ball x₀ (cylRad d (k + 1))) := by
          unfold cubeMass
          exact setIntegral_mono_set ((hA_crit (k + 1) σ hσ_next).1)
            (Eventually.of_forall (fun z => by positivity))
            (Eventually.of_forall hball_open_sub)
        exact le_trans hmono (hA_crit (k + 1) σ hσ_next).2
      have hpt := hBound r_k (A_seq (k + 1)) hrk_pos (hA_ge2 (k + 1)) u p y s hlocFlow hcrit_sub
        s ⟨by nlinarith [sq_nonneg r_k], le_rfl⟩ y (mem_ball_self hrk_pos)
      exact (le_inv_mul_iff₀ hrk_pos).mpr hpt
    -- Orlicz integral bound on `ball x₀ (2 * d)` for all `σ ∈ Icc (T - 5 * d^2) t`
    let J_t : ℝ := slowLog ((T - t)⁻¹) ^ β
    have hJt_ge1 : 1 ≤ J_t :=
      Real.one_le_rpow (slowLog_ge_one (inv_nonneg.mpr (sub_pos.mpr ht_hi).le)) hβ_pos.le
    have horlicz_slice : ∀ σ ∈ Icc (T - 5 * d ^ 2) t,
        (∫ y in ball x₀ (2 * d), ‖u σ y‖ ^ 3 / slowLog ‖u σ y‖ ^ θ) ≤ M₁ * J_t := by
      intro σ hσ
      let f : Space → ℝ := fun y => ‖u σ y‖ ^ 3 / slowLog ‖u σ y‖ ^ θ
      have hf_nn : ∀ y : Space, 0 ≤ f y := by
        intro y
        dsimp [f]
        have hpos : 0 < slowLog ‖u σ y‖ ^ θ :=
          Real.rpow_pos_of_pos (slowLog_pos (norm_nonneg _)) θ
        positivity
      have hf_cont : ContinuousOn f (closedBall x₀ (2 * d)) := by
        have hnorm_cont : ContinuousOn (fun y => ‖u σ y‖) (closedBall x₀ (2 * d)) :=
          (hu_slice_cont σ hσ).norm
        have hslow_cont : ContinuousOn (fun y => slowLog ‖u σ y‖) (closedBall x₀ (2 * d)) :=
          continuousOn_slowLog.comp hnorm_cont (fun y _ => norm_nonneg _)
        have hrpow_cont : ContinuousOn (fun y => slowLog ‖u σ y‖ ^ θ) (closedBall x₀ (2 * d)) :=
          hslow_cont.rpow_const (fun y _ => Or.inr hθ_pos.le)
        exact (hnorm_cont.pow 3).div hrpow_cont (fun y _ =>
          (Real.rpow_pos_of_pos (slowLog_pos (norm_nonneg _)) θ).ne')
      have hf_int : IntegrableOn f (ball x₀ (2 * d)) volume :=
        (hf_cont.integrableOn_compact (isCompact_closedBall x₀ (2 * d))).mono_set
          ball_subset_closedBall
      have hofReal_eq : ENNReal.ofReal (∫ y in ball x₀ (2 * d), f y) =
          ∫⁻ y in ball x₀ (2 * d), ENNReal.ofReal (f y) :=
        ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)
      have hB2_sub_B : ball x₀ (2 * d) ⊆ B := Subset.trans ball_subset_closedBall hcb2d_B
      have hlint_le : (∫⁻ y in ball x₀ (2 * d), ENNReal.ofReal (f y)) ≤
          ENNReal.ofReal (M₁ * J_t) := by
        calc
          (∫⁻ y in ball x₀ (2 * d), ENNReal.ofReal (f y))
              ≤ ∫⁻ y in B, ENNReal.ofReal (f y) := lintegral_mono_set hB2_sub_B
          _ ≤ ENNReal.ofReal (M₁ * slowLog ((T - σ)⁻¹) ^ β) :=
            hOrlicz σ (hI5_sub_δ₀ hσ)
          _ ≤ ENNReal.ofReal (M₁ * J_t) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            apply Real.rpow_le_rpow (slowLog_pos (inv_nonneg.mpr
              (sub_pos.mpr (lt_of_le_of_lt hσ.2 ht_hi)).le)).le _ hβ_pos.le
            apply slowLog_mono (inv_nonneg.mpr (sub_pos.mpr (lt_of_le_of_lt hσ.2 ht_hi)).le)
            exact inv_anti₀ (sub_pos.mpr ht_hi) (by linarith [hσ.2])
      rw [← hofReal_eq] at hlint_le
      have hMJ_nn : 0 ≤ M₁ * J_t :=
        mul_nonneg (le_trans zero_le_one hM₁_ge1) (le_trans zero_le_one hJt_ge1)
      exact (ENNReal.ofReal_le_ofReal_iff hMJ_nn).mp hlint_le
    -- Deduce `A_k^3 ≤ C_step * J_t * (2^k)^θ * (A_{k+1}^D)^θ`
    have hA_rec_pow : ∀ k : ℕ,
        (A_seq k) ^ 3 ≤ (C_step * J_t) * ((2 : ℝ) ^ k) ^ θ * ((A_seq (k + 1)) ^ D) ^ θ := by
      intro k
      have hE_bound : E_seq k ≤
          (C_star ^ θ * M₁ * J_t) * ((2 : ℝ) ^ k) ^ θ * ((A_seq (k + 1)) ^ D) ^ θ := by
        refine csSup_le (hS_ne k) ?_
        rintro _ ⟨σ, hσ, rfl⟩
        have hσ5 := hIk_sub k hσ
        let factor : ℝ := C_star ^ θ * ((2 : ℝ) ^ k) ^ θ * ((A_seq (k + 1)) ^ D) ^ θ
        have hC_star_pos : 0 < C_star := lt_of_lt_of_le zero_lt_one hC_star_ge1
        have hfactor_nn : 0 ≤ factor :=
          mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hC_star_pos.le θ)
              (Real.rpow_nonneg (by positivity) θ))
            (Real.rpow_nonneg
              (Real.rpow_nonneg (by linarith [hA_ge2 (k + 1)]) D) θ)
        let f : Space → ℝ := fun y => ‖u σ y‖ ^ 3 / slowLog ‖u σ y‖ ^ θ
        have hf_cont : ContinuousOn f (closedBall x₀ (2 * d)) := by
          have hnorm_cont : ContinuousOn (fun y => ‖u σ y‖) (closedBall x₀ (2 * d)) :=
            (hu_slice_cont σ hσ5).norm
          have hslow_cont : ContinuousOn (fun y => slowLog ‖u σ y‖) (closedBall x₀ (2 * d)) :=
            continuousOn_slowLog.comp hnorm_cont (fun y _ => norm_nonneg _)
          have hrpow_cont : ContinuousOn (fun y => slowLog ‖u σ y‖ ^ θ) (closedBall x₀ (2 * d)) :=
            hslow_cont.rpow_const (fun y _ => Or.inr hθ_pos.le)
          exact (hnorm_cont.pow 3).div hrpow_cont (fun y _ =>
            (Real.rpow_pos_of_pos (slowLog_pos (norm_nonneg _)) θ).ne')
        have hf_int_2d : IntegrableOn f (ball x₀ (2 * d)) volume :=
          (hf_cont.integrableOn_compact (isCompact_closedBall x₀ (2 * d))).mono_set
            ball_subset_closedBall
        have hBk_sub_2d : ball x₀ (cylRad d k) ⊆ ball x₀ (2 * d) :=
          ball_subset_ball (cylRad_lt hd_pos k).le
        have hf_int_Bk : IntegrableOn f (ball x₀ (cylRad d k)) volume :=
          hf_int_2d.mono_set hBk_sub_2d
        have hpt_le : ∀ y ∈ ball x₀ (cylRad d k), ‖u σ y‖ ^ 3 ≤ factor * f y := by
          intro y hy
          have hu_le := hu_sup_Qk k σ hσ y hy
          have hslow_le1 : slowLog ‖u σ y‖ ≤
              slowLog ((radScale d k)⁻¹ * doubleExp D (A_seq (k + 1))) :=
            slowLog_mono (norm_nonneg _) hu_le
          have hslow_le2 : slowLog ((radScale d k)⁻¹ * doubleExp D (A_seq (k + 1))) ≤
              C_star * (2 : ℝ) ^ k * (A_seq (k + 1)) ^ D :=
            slowLog_rescaled_doubleExp_le hd_pos hd_lt1 hD (hA_ge2 (k + 1)) k
          have hslow_rpow : slowLog ‖u σ y‖ ^ θ ≤ factor := by
            have htot := le_trans hslow_le1 hslow_le2
            calc
              slowLog ‖u σ y‖ ^ θ ≤ (C_star * (2 : ℝ) ^ k * (A_seq (k + 1)) ^ D) ^ θ :=
                Real.rpow_le_rpow (slowLog_pos (norm_nonneg _)).le htot hθ_pos.le
              _ = factor := by
                dsimp [factor]
                have hC_star_pos' : 0 < C_star := lt_of_lt_of_le zero_lt_one hC_star_ge1
                have hA_nn : 0 ≤ (A_seq (k + 1)) ^ D :=
                  Real.rpow_nonneg (by linarith [hA_ge2 (k + 1)]) D
                rw [Real.mul_rpow (mul_nonneg hC_star_pos'.le (by positivity)) hA_nn,
                  Real.mul_rpow hC_star_pos'.le (by positivity)]
          have hpos_rpow : 0 < slowLog ‖u σ y‖ ^ θ :=
            Real.rpow_pos_of_pos (slowLog_pos (norm_nonneg _)) θ
          dsimp [f]
          calc
            ‖u σ y‖ ^ 3 = slowLog ‖u σ y‖ ^ θ * (‖u σ y‖ ^ 3 / slowLog ‖u σ y‖ ^ θ) := by
              field_simp [hpos_rpow.ne']
            _ ≤ factor * (‖u σ y‖ ^ 3 / slowLog ‖u σ y‖ ^ θ) :=
              mul_le_mul_of_nonneg_right hslow_rpow (by positivity)
        unfold cubeMass
        calc
          (∫ y in ball x₀ (cylRad d k), ‖u σ y‖ ^ 3)
              ≤ ∫ y in ball x₀ (cylRad d k), factor * f y :=
            setIntegral_mono_on ((hA_crit k σ hσ).1) (hf_int_Bk.const_mul factor)
              measurableSet_ball hpt_le
          _ = factor * ∫ y in ball x₀ (cylRad d k), f y := integral_const_mul factor _
          _ ≤ factor * ∫ y in ball x₀ (2 * d), f y := by
            apply mul_le_mul_of_nonneg_left _ hfactor_nn
            have hf_nn' : ∀ y : Space, 0 ≤ f y := fun y =>
              div_nonneg (by positivity)
                (Real.rpow_pos_of_pos (slowLog_pos (norm_nonneg _)) θ).le
            exact setIntegral_mono_set hf_int_2d
              (Eventually.of_forall hf_nn') (Eventually.of_forall hBk_sub_2d)
          _ ≤ factor * (M₁ * J_t) :=
            mul_le_mul_of_nonneg_left (horlicz_slice σ hσ5) hfactor_nn
          _ = (C_star ^ θ * M₁ * J_t) * ((2 : ℝ) ^ k) ^ θ * ((A_seq (k + 1)) ^ D) ^ θ := by
            dsimp [factor]; ring
      rw [hA_cube k]
      have h2k_ge1 : 1 ≤ ((2 : ℝ) ^ k) ^ θ :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num)) hθ_pos.le
      have hAD_ge1 : 1 ≤ ((A_seq (k + 1)) ^ D) ^ θ := by
        apply Real.one_le_rpow _ hθ_pos.le
        exact Real.one_le_rpow (by linarith [hA_ge2 (k + 1)]) hD_pos.le
      have hprod_ge1 : 1 ≤ J_t * ((2 : ℝ) ^ k) ^ θ * ((A_seq (k + 1)) ^ D) ^ θ := by
        have h12 : 1 ≤ J_t * ((2 : ℝ) ^ k) ^ θ := one_le_mul_of_one_le_of_one_le hJt_ge1 h2k_ge1
        exact one_le_mul_of_one_le_of_one_le h12 hAD_ge1
      dsimp [C_step]
      nlinarith
    -- Take logarithms and apply `hNested : NestedBound`
    let x_seq : ℕ → ℝ := fun k => Real.log (A_seq k)
    let M_rec : ℝ := Real.log (C_step * J_t) / 3
    have hCJ_ge1 : 1 ≤ C_step * J_t := one_le_mul_of_one_le_of_one_le hC_step_ge1 hJt_ge1
    have hM_rec_nn : 0 ≤ M_rec := by
      dsimp [M_rec]
      exact div_nonneg (Real.log_nonneg hCJ_ge1) (by norm_num)
    have hb_rec_nn : 0 ≤ b_rec := by
      dsimp [b_rec]
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    have hq_rec_nn : 0 ≤ q_rec := by rw [hq_eq]; norm_num
    have hq_rec_lt1 : q_rec < 1 := by rw [hq_eq]; norm_num
    have hx_bdd : BddAbove (Set.range x_seq) := by
      refine ⟨Real.log ((8 + max V_t 0) ^ ((1 : ℝ) / 3)), ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp [x_seq, A_seq]
      have hAk_pos : 0 < (8 + E_seq k) ^ ((1 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by linarith [hE_nn k]) _
      apply Real.log_le_log hAk_pos
      apply Real.rpow_le_rpow (by linarith [hE_nn k]) _ (by norm_num)
      linarith [hE_le_Vt k, le_max_left V_t 0]
    have hx_step : ∀ k : ℕ, x_seq k ≤ M_rec + b_rec * (k : ℝ) + q_rec * x_seq (k + 1) := by
      intro k
      have hAk_pos : 0 < A_seq k := lt_of_lt_of_le (by norm_num) (hA_ge2 k)
      have hAk1_pos : 0 < A_seq (k + 1) := lt_of_lt_of_le (by norm_num) (hA_ge2 (k + 1))
      have hpow_pos : 0 < (2 : ℝ) ^ k := by positivity
      have hlog_ineq : Real.log ((A_seq k) ^ 3) ≤
          Real.log ((C_step * J_t) * ((2 : ℝ) ^ k) ^ θ * ((A_seq (k + 1)) ^ D) ^ θ) :=
        Real.log_le_log (pow_pos hAk_pos 3) (hA_rec_pow k)
      have hlhs : Real.log ((A_seq k) ^ 3) = 3 * x_seq k := by
        dsimp [x_seq]; rw [Real.log_pow]; ring
      have hrhs : Real.log ((C_step * J_t) * ((2 : ℝ) ^ k) ^ θ * ((A_seq (k + 1)) ^ D) ^ θ) =
          Real.log (C_step * J_t) + θ * Real.log 2 * (k : ℝ) + D * θ * x_seq (k + 1) := by
        have hp1 : 0 < C_step * J_t := lt_of_lt_of_le zero_lt_one hCJ_ge1
        have hp2 : 0 < ((2 : ℝ) ^ k) ^ θ := Real.rpow_pos_of_pos hpow_pos θ
        have hp3 : 0 < ((A_seq (k + 1)) ^ D) ^ θ :=
          Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hAk1_pos D) θ
        rw [Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne',
          Real.log_rpow hpow_pos, Real.log_pow, Real.log_rpow (Real.rpow_pos_of_pos hAk1_pos D),
          Real.log_rpow hAk1_pos]
        dsimp [x_seq]
        ring
      rw [hlhs, hrhs] at hlog_ineq
      dsimp [M_rec, b_rec, q_rec]
      linarith
    have hx0_le : x_seq 0 ≤ M_rec / (1 - q_rec) + K_b :=
      hNested hM_rec_nn hb_rec_nn hq_rec_nn hq_rec_lt1 hx_bdd hx_step
    have hexp_x0 : A_seq 0 ≤ C_iter * slowLog ((T - t)⁻¹) ^ ((1 : ℝ) / (5 * D)) := by
      have hM_div : M_rec / (1 - q_rec) = (2 / 5 : ℝ) * Real.log (C_step * J_t) := by
        dsimp [M_rec]
        rw [hq_eq]
        ring
      rw [hM_div] at hx0_le
      have hAk0_pos : 0 < A_seq 0 := lt_of_lt_of_le (by norm_num) (hA_ge2 0)
      have hCJ_pos : 0 < C_step * J_t := lt_of_lt_of_le zero_lt_one hCJ_ge1
      have h1 : A_seq 0 ≤ Real.exp ((2 / 5 : ℝ) * Real.log (C_step * J_t) + K_b) := by
        rw [← Real.exp_log hAk0_pos]
        exact Real.exp_le_exp.mpr hx0_le
      have h2 : Real.exp ((2 / 5 : ℝ) * Real.log (C_step * J_t) + K_b) =
          C_iter * slowLog ((T - t)⁻¹) ^ ((1 : ℝ) / (5 * D)) := by
        rw [add_comm, Real.exp_add, mul_comm (2 / 5 : ℝ), ← Real.rpow_def_of_pos hCJ_pos]
        dsimp [C_iter, J_t, β]
        have hslow_pos : 0 < slowLog ((T - t)⁻¹) :=
          slowLog_pos (inv_nonneg.mpr (sub_pos.mpr ht_hi).le)
        rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hslow_pos.le _),
          ← Real.rpow_mul hslow_pos.le]
        have hexp_eq : 1 / (2 * D) * (2 / 5 : ℝ) = (1 : ℝ) / (5 * D) := by
          field_simp [hD_pos.ne']
        rw [hexp_eq, mul_assoc]
      exact h1.trans_eq h2
    refine ⟨A_seq 0, hA_ge2 0, hexp_x0, ?_⟩
    simpa [cylRad_zero] using hA_crit 0
  -- Step 2: Apply `doubleExp_le_inv_rpow_quarter` and one final `LocalBound` on `ball x₀ (d / 4)`
  rcases doubleExp_le_inv_rpow_quarter D C_iter hD hC_iter_ge1 with ⟨δ₁, hδ₁_pos, hδ₁_rate⟩
  let σ₀ : ℝ := min (d ^ 2) δ₁
  have hσ₀_pos : 0 < σ₀ := lt_min (sq_pos_of_pos hd_pos) hδ₁_pos
  have hσ₀_lt_τ : σ₀ < τ := by
    have : σ₀ ≤ d ^ 2 := min_le_left _ _
    nlinarith [sq_pos_of_pos hd_pos]
  refine ⟨d, σ₀, 4 / d, hd_pos, hd_lt1, hcb2d_Ω, hσ₀_pos, hσ₀_lt_τ, min_le_left _ _,
    by positivity, ?_⟩
  intro t ht y hy
  have ht_d2 : t ∈ Ioo (T - d ^ 2) T :=
    ⟨lt_of_le_of_lt (by linarith [min_le_left (d ^ 2) δ₁]) ht.1, ht.2⟩
  rcases hA0_bound t ht_d2 with ⟨A₀, hA₀_ge2, hA₀_le, hA₀_crit⟩
  have hr_pos : 0 < d / 4 := by positivity
  have h4r : 4 * (d / 4) = d := by ring
  have h4r_sq_sub : Icc (t - 4 * (d / 4) ^ 2) t ⊆ Icc (t - d ^ 2) t := by
    intro σ hσ
    exact ⟨by nlinarith [hσ.1, sq_nonneg d], hσ.2⟩
  have hloc_final : localFlow u p x₀ t (d / 4) := by
    refine ⟨Ω, Ioo (T - τ) T, hΩ, isOpen_Ioo, ?_, ?_, hSol⟩
    · rw [h4r]
      exact Subset.trans (closedBall_subset_closedBall (by linarith)) hcb2d_Ω
    · refine Subset.trans h4r_sq_sub ?_
      intro σ hσ
      exact ⟨by nlinarith [ht_d2.1, hσ.1, sq_nonneg d], lt_of_le_of_lt hσ.2 ht.2⟩
  have hcrit_final : critical u (ball x₀ (4 * (d / 4))) (Icc (t - 4 * (d / 4) ^ 2) t) A₀ := by
    rw [h4r]
    exact fun σ hσ => hA₀_crit σ (h4r_sq_sub hσ)
  have hpt := hBound (d / 4) A₀ hr_pos hA₀_ge2 u p x₀ t hloc_final hcrit_final
    t ⟨by nlinarith [sq_nonneg d], le_rfl⟩ y hy
  have hde_le : doubleExp D A₀ ≤ (T - t) ^ (-(1 / 4 : ℝ)) := by
    apply hδ₁_rate (T - t) A₀ (sub_pos.mpr ht.2) _ hA₀_ge2 hA₀_le
    have : σ₀ ≤ δ₁ := min_le_right _ _
    linarith [ht.1]
  have hmul : (d / 4) * ‖u t y‖ ≤ (T - t) ^ (-(1 / 4 : ℝ)) := le_trans hpt hde_le
  calc
    ‖u t y‖ = (4 / d) * ((d / 4) * ‖u t y‖) := by field_simp [hd_pos.ne']
    _ ≤ (4 / d) * (T - t) ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)

/-! ## Parabolic rescaling of smooth solutions and `cylNorm` -/

/-- Parabolic rescaling of the velocity field around `(t₀, x₀)` at scale `r`. -/
def rescaleVel (u : Velocity) (t₀ : ℝ) (x₀ : Space) (r : ℝ) : Velocity :=
  fun s z => r • u (t₀ + r ^ 2 * s) (x₀ + r • z)

/-- Parabolic rescaling of the pressure field with time-dependent normalization `c`. -/
def rescalePres (p : Pressure) (c : ℝ → ℝ) (t₀ : ℝ) (x₀ : Space) (r : ℝ) : Pressure :=
  fun s z => r ^ 2 * (p (t₀ + r ^ 2 * s) (x₀ + r • z) - c (t₀ + r ^ 2 * s))

lemma fderiv_comp_translate_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Space → E) (x₀ z : Space) (r : ℝ)
    (hg : DifferentiableAt ℝ g (x₀ + r • z)) :
    fderiv ℝ (fun y => g (x₀ + r • y)) z = r • fderiv ℝ g (x₀ + r • z) := by
  have h1 : HasFDerivAt (fun _ : Space => x₀) (0 : Space →L[ℝ] Space) z :=
    hasFDerivAt_const (𝕜 := ℝ) x₀ z
  have h2 : HasFDerivAt (fun y : Space => r • y) (r • ContinuousLinearMap.id ℝ Space) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).const_smul r
  have h_aff : HasFDerivAt (fun y : Space => x₀ + r • y)
      (r • ContinuousLinearMap.id ℝ Space) z := by
    convert h1.add h2 using 1
    simp
  have hcomp : HasFDerivAt (fun y : Space => g (x₀ + r • y))
      ((fderiv ℝ g (x₀ + r • z)).comp (r • ContinuousLinearMap.id ℝ Space)) z :=
    hg.hasFDerivAt.comp z h_aff
  rw [hcomp.fderiv]
  ext w
  simp

lemma smooth_rescaleVel {u : Velocity} {Ω : Set Space} {I : Set ℝ}
    (hu : smooth u Ω I) {t₀ : ℝ} {x₀ : Space} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ r ⊆ Ω) (htime : Icc (t₀ - r ^ 2) t₀ ⊆ I) :
    smooth (rescaleVel u t₀ x₀ r) (closedBall 0 1) (Icc (-1) 0) := by
  unfold smooth rescaleVel
  let Φ : ℝ × Space → ℝ × Space := fun w => (t₀ + r ^ 2 * w.1, x₀ + r • w.2)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_snd.const_smul r))
  have hmaps : MapsTo Φ (Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space) 1) (I ×ˢ Ω) := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine ⟨htime ?_, hball ?_⟩
    · exact ⟨by nlinarith [hs.1, sq_pos_of_pos hr], by nlinarith [hs.2, sq_pos_of_pos hr]⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
      nlinarith
  have hcomp : ContDiffOn ℝ ∞ (fun w => Function.uncurry u (Φ w))
      (Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space) 1) :=
    hu.comp hΦ.contDiffOn hmaps
  exact hcomp.const_smul r

lemma smooth_zero_vel : smooth (0 : Velocity) (closedBall 0 1) (Icc (-1) 0) :=
  contDiffOn_const

lemma smooth_rescalePres {p : Pressure} {c : ℝ → ℝ} {Ω : Set Space} {I : Set ℝ}
    (hp : smooth p Ω I) (hc : ContDiffOn ℝ ∞ c I)
    {t₀ : ℝ} {x₀ : Space} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ r ⊆ Ω) (htime : Icc (t₀ - r ^ 2) t₀ ⊆ I) :
    smooth (rescalePres p c t₀ x₀ r) (closedBall 0 1) (Icc (-1) 0) := by
  unfold smooth rescalePres
  let Φ : ℝ × Space → ℝ × Space := fun w => (t₀ + r ^ 2 * w.1, x₀ + r • w.2)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_snd.const_smul r))
  have hmaps : MapsTo Φ (Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space) 1) (I ×ˢ Ω) := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine ⟨htime ?_, hball ?_⟩
    · exact ⟨by nlinarith [hs.1, sq_pos_of_pos hr], by nlinarith [hs.2, sq_pos_of_pos hr]⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
      nlinarith
  have hp_comp : ContDiffOn ℝ ∞ (fun w => Function.uncurry p (Φ w))
      (Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space) 1) :=
    hp.comp hΦ.contDiffOn hmaps
  have hc_comp : ContDiffOn ℝ ∞ (fun w : ℝ × Space => c (t₀ + r ^ 2 * w.1))
      (Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space) 1) :=
    hc.comp (contDiff_const.add (contDiff_const.mul contDiff_fst)).contDiffOn
      (fun w hw => (hmaps hw).1)
  exact contDiffOn_const.mul (hp_comp.sub hc_comp)

/-- Parabolic rescaling and time-only pressure shift preserve the zero-drift Navier–Stokes
equation on the unit cylinder. -/
lemma driftEquation_rescale {u : Velocity} {p : Pressure} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hSol : Solution u p Ω I) (c : ℝ → ℝ)
    {t₀ : ℝ} {x₀ : Space} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ r ⊆ Ω) (htime : Icc (t₀ - r ^ 2) t₀ ⊆ I) :
    driftEquation (rescaleVel u t₀ x₀ r) 0 (rescalePres p c t₀ x₀ r) := by
  intro s hs z hz
  let t : ℝ := t₀ + r ^ 2 * s
  let x : Space := x₀ + r • z
  have ht_mem : t ∈ I := by
    apply htime
    exact ⟨by nlinarith [hs.1, sq_pos_of_pos hr], by nlinarith [hs.2, sq_pos_of_pos hr]⟩
  have hx_mem : x ∈ Ω := by
    apply hball
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have hz1 : ‖z‖ < 1 := by simpa [mem_ball] using hz
    nlinarith
  -- Spatial and temporal smoothness of `u` and `p` at `(t, x)`
  have hu_t_smooth : ContDiffOn ℝ ∞ (u t) Ω :=
    hSol.velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht_mem, hy⟩)
  obtain ⟨hu_t_diffOn, hu_t_fderiv_smooth⟩ :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hu_t_smooth
  have hu_diff_at : ∀ y ∈ Ω, DifferentiableAt ℝ (u t) y := fun y hy =>
    (hu_t_diffOn y hy).differentiableAt (hΩ.mem_nhds hy)
  have hdx_diff_at : ∀ i : Fin 3, DifferentiableAt ℝ (dx (u t) i) x := by
    intro i
    have hdx_smooth : ContDiffOn ℝ ∞ (dx (u t) i) Ω := by
      unfold dx
      exact ((ContinuousLinearMap.apply ℝ Space (direction i)).contDiff.contDiffOn).comp
        hu_t_fderiv_smooth (mapsTo_univ _ _)
    exact (((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hdx_smooth).1 x hx_mem).differentiableAt
      (hΩ.mem_nhds hx_mem)
  have hp_t_smooth : ContDiffOn ℝ ∞ (p t) Ω :=
    hSol.pressure.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht_mem, hy⟩)
  have hp_diff_at : DifferentiableAt ℝ (p t) x :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hp_t_smooth).1 x hx_mem).differentiableAt
      (hΩ.mem_nhds hx_mem)
  have hu_time_smooth : ContDiffOn ℝ ∞ (fun τ : ℝ => u τ x) I :=
    hSol.velocity.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun τ hτ => ⟨hτ, hx_mem⟩)
  have hu_time_diff : DifferentiableAt ℝ (fun τ : ℝ => u τ x) t :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hI).mp hu_time_smooth).1 t ht_mem).differentiableAt
      (hI.mem_nhds ht_mem)
  -- First spatial derivative of `v s`
  let v := rescaleVel u t₀ x₀ r
  let p_tilde := rescalePres p c t₀ x₀ r
  have hfderiv_v : ∀ y : Space, x₀ + r • y ∈ Ω →
      fderiv ℝ (v s) y = (r ^ 2) • fderiv ℝ (u t) (x₀ + r • y) := by
    intro y hy
    have hcomp1 : HasFDerivAt (fun w => u t (x₀ + r • w))
        (r • fderiv ℝ (u t) (x₀ + r • y)) y := by
      rw [← fderiv_comp_translate_smul (u t) x₀ y r (hu_diff_at _ hy)]
      exact ((hu_diff_at _ hy).comp y
        ((differentiableAt_const x₀).add (differentiableAt_id.const_smul r))).hasFDerivAt
    have hcomp2 : HasFDerivAt (fun w => r • u t (x₀ + r • w))
        (r • (r • fderiv ℝ (u t) (x₀ + r • y))) y := hcomp1.const_smul r
    change fderiv ℝ (fun w => r • u t (x₀ + r • w)) y = _
    rw [hcomp2.fderiv, smul_smul, ← sq]
  -- (1) `divV 0 z = 0`
  have hdiv0 : divV ((0 : Velocity) s) z = 0 := by
    unfold divV dx
    simp
  -- (2) `divV (v s) z = 0`
  have hdiv_v : divV (v s) z = 0 := by
    unfold divV dx
    have hfv : fderiv ℝ (v s) z = (r ^ 2) • fderiv ℝ (u t) x := hfderiv_v z hx_mem
    have hsum : (∑ i : Fin 3, fderiv ℝ (v s) z (direction i) i) =
        r ^ 2 * ∑ i : Fin 3, fderiv ℝ (u t) x (direction i) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hfv]
      simp
    rw [hsum]
    have hsol := hSol.solenoidal t ht_mem x hx_mem
    unfold divV dx at hsol
    rw [hsol, mul_zero]
  -- (3) Laplacian scaling: `lap (v s) z = (r^3) • lap (u t) x`
  have hlap_v : lap (v s) z = (r ^ 3) • lap (u t) x := by
    unfold lap
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hev : dx (v s) i =ᶠ[𝓝 z] fun y => (r ^ 2) • dx (u t) i (x₀ + r • y) := by
      have hopen_pre : IsOpen ((fun y : Space => x₀ + r • y) ⁻¹' Ω) :=
        hΩ.preimage (continuous_const.add (continuous_id.const_smul r))
      filter_upwards [hopen_pre.mem_nhds hx_mem] with y hy
      unfold dx
      rw [hfderiv_v y hy]
      simp
    change fderiv ℝ (dx (v s) i) z (direction i) = _
    rw [hev.fderiv_eq]
    have hcomp1 : HasFDerivAt (fun y => dx (u t) i (x₀ + r • y))
        (r • fderiv ℝ (dx (u t) i) x) z := by
      change HasFDerivAt (fun y => dx (u t) i (x₀ + r • y))
        (r • fderiv ℝ (dx (u t) i) (x₀ + r • z)) z
      rw [← fderiv_comp_translate_smul (dx (u t) i) x₀ z r (hdx_diff_at i)]
      exact ((hdx_diff_at i).comp z
        ((differentiableAt_const x₀).add (differentiableAt_id.const_smul r))).hasFDerivAt
    have hcomp2 : HasFDerivAt (fun y => (r ^ 2) • dx (u t) i (x₀ + r • y))
        ((r ^ 2) • (r • fderiv ℝ (dx (u t) i) x)) z := hcomp1.const_smul (r ^ 2)
    rw [hcomp2.fderiv]
    change (r ^ 2) • (r • (fderiv ℝ (dx (u t) i) x (direction i))) = _
    rw [smul_smul]
    rfl
  -- (4) Time derivative scaling: `deriv (fun σ => v σ z) s = (r^3) • deriv (fun τ => u τ x) t`
  have hderiv_v : deriv (fun σ => v σ z) s = (r ^ 3) • deriv (fun τ => u τ x) t := by
    have ht_aff : HasDerivAt (fun σ : ℝ => t₀ + r ^ 2 * σ) (0 + r ^ 2 * 1) s :=
      (hasDerivAt_const s t₀).add ((hasDerivAt_id s).const_mul (r ^ 2))
    rw [zero_add, mul_one] at ht_aff
    have hcomp_t : HasDerivAt ((fun τ => u τ x) ∘ (fun σ : ℝ => t₀ + r ^ 2 * σ))
        ((r ^ 2) • deriv (fun τ => u τ x) t) s :=
      HasDerivAt.scomp s hu_time_diff.hasDerivAt ht_aff
    have hv_t : HasDerivAt (fun σ : ℝ => r • u (t₀ + r ^ 2 * σ) x)
        (r • ((r ^ 2) • deriv (fun τ => u τ x) t)) s :=
      hcomp_t.const_smul r
    have hveq : (fun σ => v σ z) = (fun σ : ℝ => r • u (t₀ + r ^ 2 * σ) x) := rfl
    rw [hveq, hv_t.deriv, smul_smul]
    congr 1
    ring
  -- (5) Convection scaling
  have hconv_v : fderiv ℝ (v s) z (((0 : Velocity) s) z + v s z) =
      (r ^ 3) • fderiv ℝ (u t) x (u t x) := by
    have h0z : ((0 : Velocity) s) z = 0 := rfl
    have hvz : v s z = r • u t x := rfl
    have hfv : fderiv ℝ (v s) z = (r ^ 2) • fderiv ℝ (u t) x := hfderiv_v z hx_mem
    rw [h0z, zero_add, hvz, hfv, map_smul]
    change r • ((r ^ 2) • (fderiv ℝ (u t) x (u t x))) = _
    rw [smul_smul]
    congr 1
    ring
  have hfderiv0 : fderiv ℝ ((0 : Velocity) s) z (v s z) = 0 := by
    simp
  -- (6) Pressure gradient scaling (independent of `c t`)
  have hgrad_p : grad (p_tilde s) z = (r ^ 3) • grad (p t) x := by
    have hp_fderiv : fderiv ℝ (p_tilde s) z = (r ^ 3) • fderiv ℝ (p t) x := by
      have hp_comp : HasFDerivAt (fun y => p t (x₀ + r • y)) (r • fderiv ℝ (p t) x) z := by
        have h1 := fderiv_comp_translate_smul (p t) x₀ z r hp_diff_at
        have hdiff_comp : DifferentiableAt ℝ (fun y => p t (x₀ + r • y)) z :=
          hp_diff_at.comp z ((differentiableAt_const x₀).add (differentiableAt_id.const_smul r))
        rw [← h1]
        exact hdiff_comp.hasFDerivAt
      have hp_sub : HasFDerivAt (fun y => p t (x₀ + r • y) - c t) (r • fderiv ℝ (p t) x) z := by
        convert hp_comp.sub (hasFDerivAt_const (𝕜 := ℝ) (c t) z) using 1
        simp
      have hp_mul : HasFDerivAt (fun y => r ^ 2 * (p t (x₀ + r • y) - c t))
          ((r ^ 2) • (r • fderiv ℝ (p t) x)) z :=
        hp_sub.const_smul (r ^ 2)
      have hpeq : p_tilde s = fun y => r ^ 2 * (p t (x₀ + r • y) - c t) := rfl
      rw [hpeq, hp_mul.fderiv, smul_smul]
      rfl
    unfold grad dx
    rw [← WithLp.toLp_smul]
    congr 1
    ext i
    rw [hp_fderiv]
    simp
  refine ⟨hdiv0, hdiv_v, ?_⟩
  rw [hderiv_v, hlap_v, hconv_v, hfderiv0, add_zero, hgrad_p]
  have hmom := hSol.momentum t (by rwa [hI.interior_eq]) x hx_mem
  have hmom_zero :
      deriv (fun τ => u τ x) t - lap (u t) x + fderiv ℝ (u t) x (u t x) + grad (p t) x = 0 := by
    have h1 := sub_eq_zero.mpr hmom
    abel_nf at h1 ⊢
    exact h1
  rw [← smul_sub, ← smul_add, ← smul_add, hmom_zero, smul_zero]

/-- Parabolic change of variables for `ℝ≥0∞`-valued space-time integrals on `(-1, 0] × B₁(0)`. -/
lemma parabolic_lintegral_rescale (t₀ : ℝ) (x₀ : Space) {r : ℝ} (hr : 0 < r)
    (F : ℝ × Space → ℝ≥0∞) :
    (∫⁻ w in Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1, F (t₀ + r ^ 2 * w.1, x₀ + r • w.2)) =
      ENNReal.ofReal ((r ^ 5)⁻¹) *
        ∫⁻ w in Ioc (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r, F w := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  let u₁ : ℝˣ := Units.mk0 (r ^ 2) hr2_pos.ne'
  let e₁ : ℝ ≃ᵐ ℝ := (Homeomorph.smul u₁).toMeasurableEquiv.trans (MeasurableEquiv.addLeft t₀)
  let u₂ : ℝˣ := Units.mk0 r hr.ne'
  let e₂ : Space ≃ᵐ Space :=
    (Homeomorph.smul u₂).toMeasurableEquiv.trans (MeasurableEquiv.addLeft x₀)
  let e : (ℝ × Space) ≃ᵐ (ℝ × Space) := MeasurableEquiv.prodCongr e₁ e₂
  have he_apply : ∀ w : ℝ × Space, e w = (t₀ + r ^ 2 * w.1, x₀ + r • w.2) := by
    rintro ⟨s, z⟩
    rfl
  have hmap₁ : Measure.map e₁ (volume : Measure ℝ) = ENNReal.ofReal ((r ^ 2)⁻¹) • volume := by
    have h1 : Measure.map (Homeomorph.smul u₁).toMeasurableEquiv (volume : Measure ℝ) =
        ENNReal.ofReal ((r ^ 2)⁻¹) • volume := by
      change Measure.map (fun s : ℝ => (r ^ 2) • s) volume = _
      rw [Measure.map_addHaar_smul volume hr2_pos.ne', Module.finrank_self, pow_one,
        abs_of_pos (inv_pos.mpr hr2_pos)]
    change Measure.map ((MeasurableEquiv.addLeft t₀) ∘ (Homeomorph.smul u₁).toMeasurableEquiv)
      volume = _
    rw [← Measure.map_map (MeasurableEquiv.addLeft t₀).measurable
      (Homeomorph.smul u₁).toMeasurableEquiv.measurable, h1,
      Measure.map_smul _ (MeasurableEquiv.addLeft t₀).measurable.aemeasurable]
    change ENNReal.ofReal ((r ^ 2)⁻¹) • Measure.map (t₀ + ·) volume = _
    rw [map_add_left_eq_self]
  have hmap₂ : Measure.map e₂ (volume : Measure Space) = ENNReal.ofReal ((r ^ 3)⁻¹) • volume := by
    have hfin : Module.finrank ℝ Space = 3 := by simp [Space]
    have h1 : Measure.map (Homeomorph.smul u₂).toMeasurableEquiv (volume : Measure Space) =
        ENNReal.ofReal ((r ^ 3)⁻¹) • volume := by
      change Measure.map (fun z : Space => r • z) volume = _
      rw [Measure.map_addHaar_smul volume hr.ne', hfin,
        abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
    change Measure.map ((MeasurableEquiv.addLeft x₀) ∘ (Homeomorph.smul u₂).toMeasurableEquiv)
      volume = _
    rw [← Measure.map_map (MeasurableEquiv.addLeft x₀).measurable
      (Homeomorph.smul u₂).toMeasurableEquiv.measurable, h1,
      Measure.map_smul _ (MeasurableEquiv.addLeft x₀).measurable.aemeasurable]
    change ENNReal.ofReal ((r ^ 3)⁻¹) • Measure.map (x₀ + ·) volume = _
    rw [map_add_left_eq_self]
  have hmap_prod : Measure.map e (volume : Measure (ℝ × Space)) =
      ENNReal.ofReal ((r ^ 5)⁻¹) • (volume : Measure (ℝ × Space)) := by
    change Measure.map (Prod.map e₁ e₂) ((volume : Measure ℝ).prod (volume : Measure Space)) = _
    rw [← Measure.map_prod_map volume volume e₁.measurable e₂.measurable, hmap₁, hmap₂,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (by positivity)]
    have hpow : (r ^ 2)⁻¹ * (r ^ 3)⁻¹ = (r ^ 5)⁻¹ := by
      field_simp [hr.ne']
    rw [hpow]
    rfl
  let S₁ : Set (ℝ × Space) := Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1
  let S₂ : Set (ℝ × Space) := Ioc (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Ioc.prod measurableSet_ball
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Ioc.prod measurableSet_ball
  have hmem_iff : ∀ w : ℝ × Space, w ∈ S₁ ↔ e w ∈ S₂ := by
    rintro ⟨s, z⟩
    rw [he_apply]
    simp only [S₁, S₂, mem_prod, mem_Ioc, mem_ball, dist_eq_norm, sub_zero,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    constructor
    · rintro ⟨⟨hs1, hs2⟩, hz⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
    · rintro ⟨⟨hs1, hs2⟩, hz⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith
      · nlinarith
      · exact (mul_lt_mul_iff_right₀ hr).mp (by simpa [mul_one] using hz)
  have hind_eq : S₁.indicator (fun w => F (e w)) = fun w => S₂.indicator F (e w) := by
    ext w
    by_cases hw : w ∈ S₁
    · have hew : e w ∈ S₂ := (hmem_iff w).mp hw
      simp [hw, hew]
    · have hew : e w ∉ S₂ := fun h => hw ((hmem_iff w).mpr h)
      simp [hw, hew]
  calc
    (∫⁻ w in S₁, F (t₀ + r ^ 2 * w.1, x₀ + r • w.2))
        = ∫⁻ w, S₁.indicator (fun w => F (e w)) w := by
          rw [lintegral_indicator hS₁_meas]
          rfl
    _ = ∫⁻ w, S₂.indicator F (e w) := by rw [hind_eq]
    _ = ∫⁻ y, S₂.indicator F y ∂(Measure.map e volume) :=
        (lintegral_map_equiv (S₂.indicator F) e).symm
    _ = ENNReal.ofReal ((r ^ 5)⁻¹) * ∫⁻ y, S₂.indicator F y := by
        rw [hmap_prod, lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal ((r ^ 5)⁻¹) * ∫⁻ y in S₂, F y := by
        rw [lintegral_indicator hS₂_meas]

lemma cylNorm_zero_drift : cylNorm (0 : Velocity) 6 = 0 := by
  unfold cylNorm
  have h0 : Function.uncurry (0 : Velocity) = fun _ => (0 : Space) := rfl
  rw [h0]
  simp

/-- Rescaled `L³` cylinder norm bound on `(T - ρ², T) × B_ρ(x₀)` for cylinders of radius `ρ / 2`
ending at `t₀ ∈ (T - ρ² / 2, T)`: the scaled integral is at most `4 * ρ⁻²` times that on the
larger cylinder. -/
lemma cylNorm_rescaleVel_le {u : Velocity} {Ω : Set Space} {T τ : ℝ}
    (hu : smooth u Ω (Ioo (T - τ) T)) {x₀ : Space} {ρ t₀ B_u : ℝ}
    (hρ : 0 < ρ) (hρ_τ : ρ ^ 2 < τ) (hball : closedBall x₀ ρ ⊆ Ω)
    (ht₀ : t₀ ∈ Ioo (T - ρ ^ 2 / 2) T) (hBu_nn : 0 ≤ B_u)
    (hBu : (∫⁻ w in Ioo (T - ρ ^ 2) T ×ˢ ball x₀ ρ,
      ENNReal.ofReal (‖u w.1 w.2‖ ^ 3)) ≤ ENNReal.ofReal B_u) :
    cylNorm (rescaleVel u t₀ x₀ (ρ / 2)) 3 ≤ (4 * ρ⁻¹ ^ 2 * B_u) ^ ((1 : ℝ) / 3) := by
  let r : ℝ := ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hball_r : closedBall x₀ r ⊆ Ω :=
    Subset.trans (closedBall_subset_closedBall (by dsimp [r]; linarith)) hball
  have hsub_cyl : Ioc (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r ⊆ Ioo (T - ρ ^ 2) T ×ˢ ball x₀ ρ := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    refine ⟨⟨?_, lt_of_le_of_lt hs.2 ht₀.2⟩, ball_subset_ball (by dsimp [r]; linarith) hy⟩
    dsimp [r] at hs
    nlinarith [ht₀.1, hs.1]
  have htime_r : Icc (t₀ - r ^ 2) t₀ ⊆ Ioo (T - τ) T := by
    intro s hs
    dsimp [r] at hs
    exact ⟨by nlinarith [ht₀.1, hs.1, hρ_τ], lt_of_le_of_lt hs.2 ht₀.2⟩
  have hsmooth_v : smooth (rescaleVel u t₀ x₀ r) (closedBall 0 1) (Icc (-1) 0) :=
    smooth_rescaleVel hu hr hball_r htime_r
  let v := rescaleVel u t₀ x₀ r
  have hv_meas : AEStronglyMeasurable (Function.uncurry v) (cylMeasure 1) := by
    unfold cylMeasure
    simp only [one_pow]
    have hcont : ContinuousOn (Function.uncurry v) (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1) :=
      hsmooth_v.continuousOn.mono (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_ball)
  unfold cylNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hv_meas]
  have hp_toReal : ((3 : ℝ≥0∞).toReal) = 3 := by norm_num
  rw [hp_toReal]
  have hintegrand : ∀ w : ℝ × Space,
      ‖Function.uncurry v w‖ₑ ^ (3 : ℝ) =
        ENNReal.ofReal (r ^ 3) *
          ENNReal.ofReal (‖u (t₀ + r ^ 2 * w.1) (x₀ + r • w.2)‖ ^ 3) := by
    rintro ⟨s, z⟩
    have hv_norm : ‖v s z‖ = r * ‖u (t₀ + r ^ 2 * s) (x₀ + r • z)‖ := by
      dsimp [v, rescaleVel]
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    change ‖v s z‖ₑ ^ (3 : ℝ) =
      ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (‖u (t₀ + r ^ 2 * s) (x₀ + r • z)‖ ^ 3)
    rw [← ofReal_norm, hv_norm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hlint_le :
      (∫⁻ w, ‖Function.uncurry v w‖ₑ ^ (3 : ℝ) ∂cylMeasure 1) ≤
        ENNReal.ofReal (4 * ρ⁻¹ ^ 2 * B_u) := by
    unfold cylMeasure
    simp only [one_pow]
    simp_rw [hintegrand]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      parabolic_lintegral_rescale t₀ x₀ hr (fun w => ENNReal.ofReal (‖u w.1 w.2‖ ^ 3)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hcoeff : r ^ 3 * (r ^ 5)⁻¹ = 4 * ρ⁻¹ ^ 2 := by
      dsimp [r]
      field_simp [hρ.ne']
      ring
    rw [hcoeff]
    calc
      ENNReal.ofReal (4 * ρ⁻¹ ^ 2) *
          (∫⁻ w in Ioc (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r, ENNReal.ofReal (‖u w.1 w.2‖ ^ 3))
          ≤ ENNReal.ofReal (4 * ρ⁻¹ ^ 2) *
              (∫⁻ w in Ioo (T - ρ ^ 2) T ×ˢ ball x₀ ρ, ENNReal.ofReal (‖u w.1 w.2‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left (lintegral_mono_set hsub_cyl) (by positivity)
      _ ≤ ENNReal.ofReal (4 * ρ⁻¹ ^ 2) * ENNReal.ofReal B_u :=
        mul_le_mul_of_nonneg_left hBu (by positivity)
      _ = ENNReal.ofReal (4 * ρ⁻¹ ^ 2 * B_u) :=
        (ENNReal.ofReal_mul (by positivity)).symm
  rw [← ENNReal.toReal_rpow]
  apply Real.rpow_le_rpow ENNReal.toReal_nonneg _ (by positivity)
  calc
    (∫⁻ w, ‖Function.uncurry v w‖ₑ ^ (3 : ℝ) ∂cylMeasure 1).toReal
        ≤ (ENNReal.ofReal (4 * ρ⁻¹ ^ 2 * B_u)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = 4 * ρ⁻¹ ^ 2 * B_u := ENNReal.toReal_ofReal (by positivity)

/-- Rescaled `L^(3/2)` pressure cylinder norm bound on `(T - ρ², T) × B_ρ(x₀)` for cylinders of
radius `ρ / 2` ending at `t₀ ∈ (T - ρ² / 2, T)`. -/
lemma cylNorm_rescalePres_le {p : Pressure} {c : ℝ → ℝ} {Ω : Set Space} {T τ : ℝ}
    (hp : smooth p Ω (Ioo (T - τ) T)) (hc : ContDiffOn ℝ ∞ c (Ioo (T - τ) T))
    {x₀ : Space} {ρ t₀ B_p : ℝ}
    (hρ : 0 < ρ) (hρ_τ : ρ ^ 2 < τ) (hball : closedBall x₀ ρ ⊆ Ω)
    (ht₀ : t₀ ∈ Ioo (T - ρ ^ 2 / 2) T) (hBp_nn : 0 ≤ B_p)
    (hBp : (∫⁻ w in Ioo (T - ρ ^ 2) T ×ˢ ball x₀ ρ,
      ENNReal.ofReal (|p w.1 w.2 - c w.1| ^ (3 / 2 : ℝ))) ≤ ENNReal.ofReal B_p) :
    cylNorm (rescalePres p c t₀ x₀ (ρ / 2)) (3 / 2) ≤ (4 * ρ⁻¹ ^ 2 * B_p) ^ ((2 : ℝ) / 3) := by
  let r : ℝ := ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hball_r : closedBall x₀ r ⊆ Ω :=
    Subset.trans (closedBall_subset_closedBall (by dsimp [r]; linarith)) hball
  have hsub_cyl : Ioc (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r ⊆ Ioo (T - ρ ^ 2) T ×ˢ ball x₀ ρ := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    refine ⟨⟨?_, lt_of_le_of_lt hs.2 ht₀.2⟩, ball_subset_ball (by dsimp [r]; linarith) hy⟩
    dsimp [r] at hs
    nlinarith [ht₀.1, hs.1]
  have htime_r : Icc (t₀ - r ^ 2) t₀ ⊆ Ioo (T - τ) T := by
    intro s hs
    dsimp [r] at hs
    exact ⟨by nlinarith [ht₀.1, hs.1, hρ_τ], lt_of_le_of_lt hs.2 ht₀.2⟩
  have hsmooth_p : smooth (rescalePres p c t₀ x₀ r) (closedBall 0 1) (Icc (-1) 0) :=
    smooth_rescalePres hp hc hr hball_r htime_r
  let p_tilde := rescalePres p c t₀ x₀ r
  have hp_meas : AEStronglyMeasurable (Function.uncurry p_tilde) (cylMeasure 1) := by
    unfold cylMeasure
    simp only [one_pow]
    have hcont : ContinuousOn (Function.uncurry p_tilde) (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1) :=
      hsmooth_p.continuousOn.mono (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_ball)
  unfold cylNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hp_meas]
  have hp_toReal : ((3 / 2 : ℝ≥0∞).toReal) = (3 / 2 : ℝ) := by norm_num
  rw [hp_toReal]
  have hintegrand : ∀ w : ℝ × Space,
      ‖Function.uncurry p_tilde w‖ₑ ^ (3 / 2 : ℝ) =
        ENNReal.ofReal (r ^ 3) *
          ENNReal.ofReal (|p (t₀ + r ^ 2 * w.1) (x₀ + r • w.2) - c (t₀ + r ^ 2 * w.1)| ^
            (3 / 2 : ℝ)) := by
    rintro ⟨s, z⟩
    have hp_norm : ‖p_tilde s z‖ =
        r ^ 2 * |p (t₀ + r ^ 2 * s) (x₀ + r • z) - c (t₀ + r ^ 2 * s)| := by
      change |r ^ 2 * (p (t₀ + r ^ 2 * s) (x₀ + r • z) - c (t₀ + r ^ 2 * s))| = _
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    change ‖p_tilde s z‖ₑ ^ (3 / 2 : ℝ) =
      ENNReal.ofReal (r ^ 3) *
        ENNReal.ofReal (|p (t₀ + r ^ 2 * s) (x₀ + r • z) - c (t₀ + r ^ 2 * s)| ^ (3 / 2 : ℝ))
    rw [← ofReal_norm, hp_norm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (sq_nonneg r) (abs_nonneg _), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le]
    have hexp : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast r 3]
  have hlint_le :
      (∫⁻ w, ‖Function.uncurry p_tilde w‖ₑ ^ (3 / 2 : ℝ) ∂cylMeasure 1) ≤
        ENNReal.ofReal (4 * ρ⁻¹ ^ 2 * B_p) := by
    unfold cylMeasure
    simp only [one_pow]
    simp_rw [hintegrand]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      parabolic_lintegral_rescale t₀ x₀ hr
        (fun w => ENNReal.ofReal (|p w.1 w.2 - c w.1| ^ (3 / 2 : ℝ))),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hcoeff : r ^ 3 * (r ^ 5)⁻¹ = 4 * ρ⁻¹ ^ 2 := by
      dsimp [r]
      field_simp [hρ.ne']
      ring
    rw [hcoeff]
    calc
      ENNReal.ofReal (4 * ρ⁻¹ ^ 2) *
          (∫⁻ w in Ioc (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r,
            ENNReal.ofReal (|p w.1 w.2 - c w.1| ^ (3 / 2 : ℝ)))
          ≤ ENNReal.ofReal (4 * ρ⁻¹ ^ 2) *
              (∫⁻ w in Ioo (T - ρ ^ 2) T ×ˢ ball x₀ ρ,
                ENNReal.ofReal (|p w.1 w.2 - c w.1| ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (lintegral_mono_set hsub_cyl) (by positivity)
      _ ≤ ENNReal.ofReal (4 * ρ⁻¹ ^ 2) * ENNReal.ofReal B_p :=
        mul_le_mul_of_nonneg_left hBp (by positivity)
      _ = ENNReal.ofReal (4 * ρ⁻¹ ^ 2 * B_p) :=
        (ENNReal.ofReal_mul (by positivity)).symm
  have h1div : (1 : ℝ) / (3 / 2 : ℝ) = (2 : ℝ) / 3 := by norm_num
  rw [h1div, ← ENNReal.toReal_rpow]
  apply Real.rpow_le_rpow ENNReal.toReal_nonneg _ (by positivity)
  calc
    (∫⁻ w, ‖Function.uncurry p_tilde w‖ₑ ^ (3 / 2 : ℝ) ∂cylMeasure 1).toReal
        ≤ (ENNReal.ofReal (4 * ρ⁻¹ ^ 2 * B_p)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = 4 * ρ⁻¹ ^ 2 * B_p := ENNReal.toReal_ofReal (by positivity)

/-! ## Shrinking-cylinder integrals and 3D dyadic-shell difference-kernel bound -/

lemma abs_sub_rpow_three_halves_le (a b : ℝ) :
    |a - b| ^ (3 / 2 : ℝ) ≤ 4 * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) := by
  let m : ℝ := max |a| |b|
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg a) (le_max_left _ _)
  have hab : |a - b| ≤ 2 * m := by
    have h1 : |a - b| ≤ |a| + |b| := abs_sub a b
    have h2 : |a| ≤ m := le_max_left _ _
    have h3 : |b| ≤ m := le_max_right _ _
    linarith
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc
      (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hm_pow : m ^ (3 / 2 : ℝ) ≤ |a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ) := by
    dsimp [m]
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]
      linarith [Real.rpow_nonneg (abs_nonneg a) (3 / 2 : ℝ)]
    · rw [max_eq_left h]
      linarith [Real.rpow_nonneg (abs_nonneg b) (3 / 2 : ℝ)]
  calc
    |a - b| ^ (3 / 2 : ℝ) ≤ (2 * m) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hab (by norm_num)
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hm_nn
    _ ≤ 4 * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) := by
      have hm_pow_nn : 0 ≤ m ^ (3 / 2 : ℝ) := Real.rpow_nonneg hm_nn _
      nlinarith

lemma abs_add_three_rpow_three_halves_le (a b c : ℝ) :
    |a + b + c| ^ (3 / 2 : ℝ) ≤
      9 * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ) + |c| ^ (3 / 2 : ℝ)) := by
  let m : ℝ := max |a| (max |b| |c|)
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg a) (le_max_left _ _)
  have habc : |a + b + c| ≤ 3 * m := by
    have h1 : |a + b + c| ≤ |a + b| + |c| := abs_add_le (a + b) c
    have h2 : |a + b| ≤ |a| + |b| := abs_add_le a b
    have ha : |a| ≤ m := le_max_left _ _
    have hb : |b| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hc : |c| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have h3pow : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 9 := by
    calc
      (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 9 := by norm_num
  have hm_pow :
      m ^ (3 / 2 : ℝ) ≤ |a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ) + |c| ^ (3 / 2 : ℝ) := by
    dsimp [m]
    rcases le_total |b| |c| with hbc | hbc
    · rw [max_eq_right hbc]
      rcases le_total |a| |c| with hac | hac
      · rw [max_eq_right hac]
        linarith [Real.rpow_nonneg (abs_nonneg a) (3 / 2 : ℝ),
          Real.rpow_nonneg (abs_nonneg b) (3 / 2 : ℝ)]
      · rw [max_eq_left hac]
        linarith [Real.rpow_nonneg (abs_nonneg b) (3 / 2 : ℝ),
          Real.rpow_nonneg (abs_nonneg c) (3 / 2 : ℝ)]
    · rw [max_eq_left hbc]
      rcases le_total |a| |b| with hab | hab
      · rw [max_eq_right hab]
        linarith [Real.rpow_nonneg (abs_nonneg a) (3 / 2 : ℝ),
          Real.rpow_nonneg (abs_nonneg c) (3 / 2 : ℝ)]
      · rw [max_eq_left hab]
        linarith [Real.rpow_nonneg (abs_nonneg b) (3 / 2 : ℝ),
          Real.rpow_nonneg (abs_nonneg c) (3 / 2 : ℝ)]
  calc
    |a + b + c| ^ (3 / 2 : ℝ) ≤ (3 * m) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) habc (by norm_num)
    _ = (3 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hm_nn
    _ ≤ 9 * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ) + |c| ^ (3 / 2 : ℝ)) := by
      have hm_pow_nn : 0 ≤ m ^ (3 / 2 : ℝ) := Real.rpow_nonneg hm_nn _
      nlinarith

/-- Exact Lebesgue integral of `(T - t)^(-3/4)` over `(T - σ, T)`. -/
lemma lintegral_inv_sub_rpow_three_quarters {T σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ t in Ioo (T - σ) T, ENNReal.ofReal ((T - t) ^ (-(3 / 4 : ℝ)))) =
      ENNReal.ofReal (4 * σ ^ ((1 : ℝ) / 4)) := by
  let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (-(3 / 4 : ℝ)))
  have hind_eq : (Ioo (T - σ) T).indicator (fun t => g (T - t)) =
      fun t => (Ioo (0 : ℝ) σ).indicator g (T - t) := by
    ext t
    have hmem : t ∈ Ioo (T - σ) T ↔ T - t ∈ Ioo (0 : ℝ) σ := by
      simp only [mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Ioo (T - σ) T
    · have hTt : T - t ∈ Ioo (0 : ℝ) σ := hmem.mp ht
      simp [ht, hTt]
    · have hTt : T - t ∉ Ioo (0 : ℝ) σ := fun h => ht (hmem.mpr h)
      simp [ht, hTt]
  have hshift :
      (∫⁻ t in Ioo (T - σ) T, g (T - t)) = ∫⁻ s in Ioo (0 : ℝ) σ, g s := by
    rw [← lintegral_indicator measurableSet_Ioo, hind_eq,
      lintegral_sub_left_eq_self ((Ioo (0 : ℝ) σ).indicator g) T,
      lintegral_indicator measurableSet_Ioo]
  rw [show (∫⁻ t in Ioo (T - σ) T, ENNReal.ofReal ((T - t) ^ (-(3 / 4 : ℝ)))) =
    ∫⁻ t in Ioo (T - σ) T, g (T - t) from rfl, hshift, restrict_Ioo_eq_restrict_Ioc]
  have hint_iv : IntervalIntegrable (fun s : ℝ => s ^ (-(3 / 4 : ℝ))) volume 0 σ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_Ioc : IntegrableOn (fun s : ℝ => s ^ (-(3 / 4 : ℝ))) (Ioc 0 σ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 σ)] fun s : ℝ => s ^ (-(3 / 4 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.rpow_nonneg hs.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn, ← intervalIntegral.integral_of_le hσ.le,
    integral_rpow (Or.inl (by norm_num))]
  congr 1
  have hexp : -(3 / 4 : ℝ) + 1 = (1 / 4 : ℝ) := by norm_num
  rw [hexp, Real.zero_rpow (by norm_num)]
  ring

lemma setLIntegral_prod_le {s : Set ℝ} {t : Set Space} (F : ℝ × Space → ℝ≥0∞) :
    (∫⁻ w in s ×ˢ t, F w) ≤ ∫⁻ x in s, ∫⁻ y in t, F (x, y) := by
  have hvol : (volume : Measure (ℝ × Space)).restrict (s ×ˢ t) =
      ((volume : Measure ℝ).restrict s).prod ((volume : Measure Space).restrict t) :=
    (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space)) s t).symm
  rw [hvol]
  exact lintegral_prod_le F

lemma setLIntegral_prod_eq {s : Set ℝ} {t : Set Space} (F : ℝ × Space → ℝ≥0∞)
    (hF : AEMeasurable F ((volume : Measure (ℝ × Space)).restrict (s ×ˢ t))) :
    (∫⁻ w in s ×ˢ t, F w) = ∫⁻ x in s, ∫⁻ y in t, F (x, y) := by
  change ∫⁻ w in s ×ˢ t, F w ∂((volume : Measure ℝ).prod (volume : Measure Space)) = _
  exact setLIntegral_prod F hF

/-- Space-time cylinder integral bound for any function majorized by `M * (T - t)^(-3/4)` on
`(T - σ, T) × B_r(x₀)`. -/
lemma lintegral_cyl_inv_sub_three_quarters {T σ r_ball M : ℝ} (x₀ : Space)
    (hσ : 0 < σ) (hr : 0 < r_ball) (hM : 0 ≤ M) (F : ℝ × Space → ℝ≥0∞)
    (hF : ∀ t ∈ Ioo (T - σ) T, ∀ y ∈ ball x₀ r_ball,
      F (t, y) ≤ ENNReal.ofReal (M * (T - t) ^ (-(3 / 4 : ℝ)))) :
    (∫⁻ w in Ioo (T - σ) T ×ˢ ball x₀ r_ball, F w) ≤
      ENNReal.ofReal (16 * Real.pi / 3 * M * r_ball ^ 3 * σ ^ ((1 : ℝ) / 4)) := by
  let S : Set (ℝ × Space) := Ioo (T - σ) T ×ˢ ball x₀ r_ball
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_ball
  let G : ℝ × Space → ℝ≥0∞ := fun w => ENNReal.ofReal (M * (T - w.1) ^ (-(3 / 4 : ℝ)))
  have hmono : (∫⁻ w in S, F w) ≤ ∫⁻ w in S, G w := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS_meas] with ⟨t, y⟩ ⟨ht, hy⟩
    exact hF t ht y hy
  have hprod : (∫⁻ w in S, G w) ≤
      ∫⁻ t in Ioo (T - σ) T, ∫⁻ _y in ball x₀ r_ball,
        ENNReal.ofReal (M * (T - t) ^ (-(3 / 4 : ℝ))) :=
    setLIntegral_prod_le G
  have heval :
      (∫⁻ t in Ioo (T - σ) T, ∫⁻ _y in ball x₀ r_ball,
        ENNReal.ofReal (M * (T - t) ^ (-(3 / 4 : ℝ)))) =
        ENNReal.ofReal (16 * Real.pi / 3 * M * r_ball ^ 3 * σ ^ ((1 : ℝ) / 4)) := by
    simp only [lintegral_const, Measure.restrict_apply_univ,
      EuclideanSpace.volume_ball_fin_three]
    have hvol_ne : (ENNReal.ofReal r_ball ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    rw [lintegral_mul_const' _ _ hvol_ne]
    have hsplit : ∀ t : ℝ,
        ENNReal.ofReal (M * (T - t) ^ (-(3 / 4 : ℝ))) =
          ENNReal.ofReal M * ENNReal.ofReal ((T - t) ^ (-(3 / 4 : ℝ))) :=
      fun _ => ENNReal.ofReal_mul hM
    simp_rw [hsplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_inv_sub_rpow_three_quarters hσ, ← ENNReal.ofReal_pow hr.le 3,
      ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  exact (hmono.trans hprod).trans_eq heval

/-- Elementary dyadic interval search without logarithms. -/
lemma exists_step_interval {a : ℕ → ℝ} {x : ℝ} :
    ∀ N : ℕ, a 0 ≤ x → x < a N → ∃ m < N, a m ≤ x ∧ x < a (m + 1)
  | 0, h0, hN => absurd (lt_of_le_of_lt h0 hN) (lt_irrefl (a 0))
  | N + 1, h0, hN1 => by
      by_cases hx : x < a N
      · rcases exists_step_interval N h0 hx with ⟨m, hm, hlo, hhi⟩
        exact ⟨m, Nat.lt_succ_of_lt hm, hlo, hhi⟩
      · exact ⟨N, Nat.lt_succ_self N, not_lt.mp hx, hN1⟩

lemma geom_half_sum_le_two (N : ℕ) :
    (∑ m ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ m) ≤ 2 := by
  have heq : ∀ n : ℕ, (∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ m) =
      2 - 2 * ((2 : ℝ)⁻¹) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq N]
  have hnn : 0 ≤ 2 * ((2 : ℝ)⁻¹) ^ N := by positivity
  linarith

/-- 3D dyadic-shell integral bound `∫_{B_R \ B_{2ρ}} |z - x₀|⁻⁴ dz ≤ 32π / (3ρ)`. -/
lemma lintegral_inv_dist_pow_four_annulus (x₀ : Space) {ρ : ℝ} (R : ℝ)
    (hρ : 0 < ρ) :
    (∫⁻ z in ball x₀ R \ ball x₀ (2 * ρ), ENNReal.ofReal (‖z - x₀‖⁻¹ ^ 4)) ≤
      ENNReal.ofReal (32 * Real.pi / (3 * ρ)) := by
  by_cases hR : 2 * ρ < R
  · let N : ℕ := Nat.ceil (R / (2 * ρ)) + 1
    have hN_cover : R ≤ (2 : ℝ) ^ N * (2 * ρ) := by
      have h1 : R / (2 * ρ) ≤ (N : ℝ) := by
        dsimp [N]
        push_cast
        linarith [Nat.le_ceil (R / (2 * ρ))]
      have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
        induction N with
        | zero => simp
        | succ m ih =>
          push_cast
          rw [pow_succ']
          have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          linarith
      exact (div_le_iff₀ (by positivity)).mp (le_trans h1 h2)
    let shell : ℕ → Set Space := fun m =>
      ball x₀ ((2 : ℝ) ^ (m + 1) * (2 * ρ)) \ ball x₀ ((2 : ℝ) ^ m * (2 * ρ))
    have hshell_meas : ∀ m : ℕ, MeasurableSet (shell m) :=
      fun _ => measurableSet_ball.diff measurableSet_ball
    let f : Space → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z - x₀‖⁻¹ ^ 4)
    have hf_meas : Measurable f :=
      ((((continuous_id.sub continuous_const).norm.measurable).inv).pow_const 4).ennreal_ofReal
    have hsub_shells : ∀ z ∈ ball x₀ R \ ball x₀ (2 * ρ), ∃ m ∈ Finset.range N, z ∈ shell m := by
      intro z ⟨hzR, hz2ρ⟩
      have hlo : (2 : ℝ) ^ 0 * (2 * ρ) ≤ dist z x₀ := by
        simpa using not_lt.mp (by simpa [mem_ball] using hz2ρ)
      have hhi : dist z x₀ < (2 : ℝ) ^ N * (2 * ρ) :=
        lt_of_lt_of_le (mem_ball.mp hzR) hN_cover
      rcases exists_step_interval (a := fun m => (2 : ℝ) ^ m * (2 * ρ)) N hlo hhi with
        ⟨m, hm, hmlo, hmhi⟩
      refine ⟨m, Finset.mem_range.mpr hm, ?_, ?_⟩
      · exact mem_ball.mpr hmhi
      · simpa [mem_ball] using not_lt.mpr hmlo
    have hind_le_sum : ∀ z : Space,
        (ball x₀ R \ ball x₀ (2 * ρ)).indicator f z ≤
          ∑ m ∈ Finset.range N, (shell m).indicator f z := by
      intro z
      by_cases hz : z ∈ ball x₀ R \ ball x₀ (2 * ρ)
      · rcases hsub_shells z hz with ⟨m₀, hm₀_mem, hm₀_shell⟩
        rw [indicator_of_mem hz]
        calc
          f z = (shell m₀).indicator f z := (indicator_of_mem hm₀_shell f).symm
          _ ≤ ∑ m ∈ Finset.range N, (shell m).indicator f z :=
            Finset.single_le_sum (f := fun m => (shell m).indicator f z)
              (fun m _ => by positivity) hm₀_mem
      · rw [indicator_of_notMem hz]
        positivity
    have hshell_bound : ∀ m : ℕ,
        (∫⁻ z in shell m, f z) ≤
          ENNReal.ofReal (16 * Real.pi / (3 * ρ) * ((2 : ℝ)⁻¹) ^ m) := by
      intro m
      let P : ℝ := (2 : ℝ) ^ m
      have hP_pos : 0 < P := by dsimp [P]; positivity
      have hP_ne : P ≠ 0 := hP_pos.ne'
      let r_lo : ℝ := P * (2 * ρ)
      let r_hi : ℝ := (2 * P) * (2 * ρ)
      have hr_hi_eq : (2 : ℝ) ^ (m + 1) * (2 * ρ) = r_hi := by
        dsimp [r_hi, P]; rw [pow_succ']
      have hr_lo_pos : 0 < r_lo := by dsimp [r_lo]; positivity
      have hr_hi_pos : 0 < r_hi := by dsimp [r_hi]; positivity
      have hpt : ∀ z ∈ shell m, f z ≤ ENNReal.ofReal ((r_lo⁻¹) ^ 4) := by
        intro z ⟨_, hz_not_lo⟩
        dsimp [f]
        apply ENNReal.ofReal_le_ofReal
        have hdist_ge : r_lo ≤ ‖z - x₀‖ := by
          have : ¬ dist z x₀ < r_lo := by simpa [mem_ball, r_lo, P] using hz_not_lo
          simpa [dist_eq_norm] using not_lt.mp this
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr_lo_pos hdist_ge) 4
      have h1 : (∫⁻ z in shell m, f z) ≤ ∫⁻ _z in shell m, ENNReal.ofReal ((r_lo⁻¹) ^ 4) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hshell_meas m)] with z hz
        exact hpt z hz
      have h2 : (∫⁻ _z in shell m, ENNReal.ofReal ((r_lo⁻¹) ^ 4)) ≤
          ∫⁻ _z in ball x₀ r_hi, ENNReal.ofReal ((r_lo⁻¹) ^ 4) := by
        dsimp [shell]
        rw [hr_hi_eq]
        exact lintegral_mono_set sdiff_subset
      have h3 : (∫⁻ _z in ball x₀ r_hi, ENNReal.ofReal ((r_lo⁻¹) ^ 4)) =
          ENNReal.ofReal (16 * Real.pi / (3 * ρ) * ((2 : ℝ)⁻¹) ^ m) := by
        rw [lintegral_const, Measure.restrict_apply_univ, EuclideanSpace.volume_ball_fin_three,
          ← ENNReal.ofReal_pow hr_hi_pos.le 3, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hinvP : ((2 : ℝ)⁻¹) ^ m = P⁻¹ := by dsimp [P]; exact inv_pow 2 m
        rw [hinvP]
        dsimp [r_lo, r_hi]
        field_simp [hρ.ne', hP_ne]
        ring
      exact (h1.trans h2).trans_eq h3
    calc
      (∫⁻ z in ball x₀ R \ ball x₀ (2 * ρ), f z)
          = ∫⁻ z, (ball x₀ R \ ball x₀ (2 * ρ)).indicator f z :=
        (lintegral_indicator (measurableSet_ball.diff measurableSet_ball) f).symm
      _ ≤ ∫⁻ z, ∑ m ∈ Finset.range N, (shell m).indicator f z :=
        lintegral_mono hind_le_sum
      _ = ∑ m ∈ Finset.range N, ∫⁻ z, (shell m).indicator f z :=
        lintegral_finsetSum _ (fun m _ => hf_meas.indicator (hshell_meas m))
      _ = ∑ m ∈ Finset.range N, ∫⁻ z in shell m, f z := by
        refine Finset.sum_congr rfl (fun m _ => lintegral_indicator (hshell_meas m) f)
      _ ≤ ∑ m ∈ Finset.range N, ENNReal.ofReal (16 * Real.pi / (3 * ρ) * ((2 : ℝ)⁻¹) ^ m) :=
        Finset.sum_le_sum (fun m _ => hshell_bound m)
      _ = ENNReal.ofReal (16 * Real.pi / (3 * ρ) * ∑ m ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ m) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
      _ ≤ ENNReal.ofReal (32 * Real.pi / (3 * ρ)) := by
        apply ENNReal.ofReal_le_ofReal
        have hsum := geom_half_sum_le_two N
        have hcoeff_nn : 0 ≤ 16 * Real.pi / (3 * ρ) := by positivity
        calc
          16 * Real.pi / (3 * ρ) * (∑ m ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ m)
              ≤ 16 * Real.pi / (3 * ρ) * 2 := mul_le_mul_of_nonneg_left hsum hcoeff_nn
          _ = 32 * Real.pi / (3 * ρ) := by ring
  · have hemp : ball x₀ R \ ball x₀ (2 * ρ) = ∅ :=
      sdiff_eq_empty.mpr (ball_subset_ball (not_lt.mp hR))
    rw [hemp]
    simp

/-! ## Universal textbook inputs for pressure decomposition and harmonic interior estimates -/

/-- Standard double Riesz transform `Π(v, S) = ∑_{i,j} R_i R_j (1_S v_i v_j)` on `ℝ³`:
1. Interior smoothness on balls where `u` is smooth, and exterior smoothness plus pointwise
   additivity on `B_{2ρ}` when splitting `B_R = B_{2ρ} ∪ (B_R \ B_{2ρ})`.
2. Calderón–Zygmund `L^(3/2)(ℝ³)` boundedness on `1_{B_r} (v ⊗ v)`.
3. Singular-integral difference-kernel estimate `O(ρ |z - x₀|⁻⁴)` on `B_ρ(x₀)` for sources
   outside `B_{2ρ}(x₀)`.
4. Navier–Stokes pressure Poisson equation `-Δp = ∂_i ∂_j (u_i u_j)` on `B_R(x₀)`, making
   `p - Π(u t, B_R)` spatially harmonic on `B_R(x₀)`. -/
def CalderonZygmundPressure : Prop :=
  ∃ (RieszP : (Space → Space) → Set Space → Space → ℝ) (C_cz C_ker : ℝ),
    0 < C_cz ∧ 0 < C_ker ∧
    (∀ (u : Velocity) (Ω : Set Space) (I : Set ℝ), IsOpen Ω → IsOpen I → smooth u Ω I →
      ∀ (x₀ : Space) (R : ℝ), 0 < R → closedBall x₀ R ⊆ Ω →
        ContDiffOn ℝ ∞ (fun w : ℝ × Space => RieszP (u w.1) (ball x₀ R) w.2) (I ×ˢ ball x₀ R)) ∧
    (∀ (u : Velocity) (Ω : Set Space) (I : Set ℝ), IsOpen Ω → IsOpen I → smooth u Ω I →
      ∀ (x₀ : Space) (R ρ : ℝ), 0 < ρ → 2 * ρ < R → closedBall x₀ R ⊆ Ω →
        ContDiffOn ℝ ∞ (fun w : ℝ × Space => RieszP (u w.1) (ball x₀ R \ ball x₀ (2 * ρ)) w.2)
          (I ×ˢ ball x₀ (2 * ρ)) ∧
        ∀ t ∈ I, ∀ y ∈ ball x₀ (2 * ρ),
          RieszP (u t) (ball x₀ R) y =
            RieszP (u t) (ball x₀ (2 * ρ)) y + RieszP (u t) (ball x₀ R \ ball x₀ (2 * ρ)) y) ∧
    (∀ (v : Space → Space) (x₀ : Space) (r : ℝ), 0 < r → ContinuousOn v (closedBall x₀ r) →
      (∫⁻ y, ENNReal.ofReal (|RieszP v (ball x₀ r) y| ^ (3 / 2 : ℝ))) ≤
        ENNReal.ofReal C_cz * ∫⁻ y in ball x₀ r, ENNReal.ofReal (‖v y‖ ^ 3)) ∧
    (∀ (v : Space → Space) (x₀ : Space) (R ρ : ℝ), 0 < ρ → 2 * ρ < R →
      ContinuousOn v (closedBall x₀ R) →
      ∀ y ∈ ball x₀ ρ,
        ENNReal.ofReal |RieszP v (ball x₀ R \ ball x₀ (2 * ρ)) y -
            RieszP v (ball x₀ R \ ball x₀ (2 * ρ)) x₀| ≤
          ENNReal.ofReal (C_ker * ρ) *
            ∫⁻ z in ball x₀ R \ ball x₀ (2 * ρ),
              ENNReal.ofReal (‖v z‖ ^ 2 * ‖z - x₀‖⁻¹ ^ 4)) ∧
    (∀ (u : Velocity) (p : Pressure) (Ω : Set Space) (I : Set ℝ),
      IsOpen Ω → IsOpen I → Solution u p Ω I →
      ∀ (x₀ : Space) (R : ℝ), 0 < R → closedBall x₀ R ⊆ Ω →
        ∀ t ∈ I, ∀ y ∈ ball x₀ R, lap (fun z => p t z - RieszP (u t) (ball x₀ R) z) y = 0)

/-! ## Pressure smallness check and final contradiction with interior singularity -/

/-- Corollary 6.2 (`LocalBound → LocalOrlicz`) parameterized by `NestedBound`, `JiaSverak21`,
Calderón–Zygmund pressure representation, and interior harmonic estimates. -/
theorem localOrlicz_of_localBound_and_nested
    (hNested : NestedBound)
    (hJS : JiaSverak21)
    (hCZ : CalderonZygmundPressure)
    (hHarm : HarmonicInteriorEstimate) :
    LocalBound → LocalOrlicz := by
  rintro ⟨C_loc, hC_loc_pos, hBound_raw⟩
  let D : ℝ := max C_loc 2
  have hD_ge2 : 2 ≤ D := le_max_right C_loc 2
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) hD_ge2
  have hBound : ∀ (r A : ℝ), 0 < r → 2 ≤ A →
      ∀ (u : Velocity) (p : Pressure) (x : Space) (t : ℝ), localFlow u p x t r →
      critical u (ball x (4 * r)) (Icc (t - 4 * r ^ 2) t) A →
      ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ ball x r, r * ‖u s y‖ ≤ doubleExp D A := by
    intro r A hr hA u p x t hloc hcrit s hs y hy
    exact le_trans (hBound_raw r A hr hA u p x t hloc hcrit s hs y hy)
      (doubleExp_mono_const hC_loc_pos (le_max_left C_loc 2) hA)
  refine ⟨1 / (2 * D), 1 / (2 * D), by positivity, by positivity, ?_⟩
  intro Ω hΩ T τ hτ u p hSol hSuit x₀ hSing B hB_nhds hB_sub
  by_contra hNotBlowup
  -- Part 1: Nested-cylinder iteration gives `‖u t y‖ ≤ K_u * (T - t)^(-1/4)` on `ball x₀ (d/4)`
  rcases subcritical_rate_of_not_orliczBlowup hNested hD_ge2 hBound hΩ hτ hSol
    hB_nhds hB_sub hNotBlowup with
    ⟨d, σ₀, K_u, hd_pos, _hd_lt1, hcb2d_Ω, hσ₀_pos, hσ₀_lt_τ, _hσ₀_d2, hKu_pos, hu_rate⟩
  -- Unpack `JiaSverak21`, `CalderonZygmundPressure`, and `HarmonicInteriorEstimate`
  rcases hJS with ⟨ε_js, C_js, hε_js_pos, hC_js_pos, hJS_bound⟩
  rcases hCZ with ⟨RieszP, C_cz, C_ker, hC_cz_pos, hC_ker_pos,
    hRiesz_int_smooth, hRiesz_ext_split, hRiesz_cz, hRiesz_ker, hRiesz_harm⟩
  rcases hHarm with ⟨C_harm, hC_harm_pos, hHarm_est⟩
  let R₀ : ℝ := d / 8
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hcbR₀_d4 : closedBall x₀ R₀ ⊆ ball x₀ (d / 4) := by
    intro y hy
    rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hy) (by dsimp [R₀]; linarith)
  have hcbR₀_Ω : closedBall x₀ R₀ ⊆ Ω :=
    Subset.trans (closedBall_subset_closedBall (by dsimp [R₀]; linarith)) hcb2d_Ω
  have hu_slice_cont_R₀ : ∀ t ∈ Ioo (T - τ) T, ContinuousOn (u t) (closedBall x₀ R₀) := by
    intro t ht
    have hmk : Continuous (fun z : Space => (t, z)) := continuous_const.prodMk continuous_id
    exact hSol.velocity.continuousOn.comp hmk.continuousOn (fun z hz => ⟨ht, hcbR₀_Ω hz⟩)
  -- Part 2: Harmonic remainder `p_h(t, z) = p(t, z) - RieszP(u t, B_{d/8})(z)` is in `L^(3/2)` on
  -- `(T - σ₀, T) × B_{d/8}(x₀)` using `suitableTo` and Calderón–Zygmund on `B_{d/8}(x₀)`.
  let I_σ : Set ℝ := Ioo (T - σ₀) T
  have hI_σ_sub : I_σ ⊆ Ioo (T - τ) T := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  let p_Riesz : ℝ → Space → ℝ := fun t z => RieszP (u t) (ball x₀ R₀) z
  let p_h : ℝ → Space → ℝ := fun t z => p t z - p_Riesz t z
  have hp_Riesz_smooth : ContDiffOn ℝ ∞ (Function.uncurry p_Riesz) (Ioo (T - τ) T ×ˢ ball x₀ R₀) :=
    hRiesz_int_smooth u Ω (Ioo (T - τ) T) hΩ isOpen_Ioo hSol.velocity x₀ R₀ hR₀_pos hcbR₀_Ω
  have hp_h_smooth : ContDiffOn ℝ ∞ (Function.uncurry p_h) (Ioo (T - τ) T ×ˢ ball x₀ R₀) := by
    have hp_sub : ContDiffOn ℝ ∞ (Function.uncurry p) (Ioo (T - τ) T ×ˢ ball x₀ R₀) :=
      hSol.pressure.mono (prod_mono Subset.rfl (Subset.trans ball_subset_closedBall hcbR₀_Ω))
    exact hp_sub.sub hp_Riesz_smooth
  -- Finite `L^(3/2)` integral of `p` on `I_σ ×ˢ ball x₀ R₀` from `suitableTo`
  have hp_memLp : MemLp (Function.uncurry p) (3 / 2)
      (volume.restrict (I_σ ×ˢ ball x₀ R₀)) :=
    (hSuit.2 x₀ R₀ σ₀ hR₀_pos hcbR₀_Ω hσ₀_pos hσ₀_lt_τ).2.2
  have hp_lint_lt_top :
      (∫⁻ w in I_σ ×ˢ ball x₀ R₀, ENNReal.ofReal (|p w.1 w.2| ^ (3 / 2 : ℝ))) < ⊤ := by
    have hel := hp_memLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hp_memLp.aestronglyMeasurable] at hel
    have hp_tr : ((3 / 2 : ℝ≥0∞).toReal) = (3 / 2 : ℝ) := by norm_num
    rw [hp_tr] at hel
    have heq : ∀ w : ℝ × Space,
        ENNReal.ofReal (|p w.1 w.2| ^ (3 / 2 : ℝ)) = ‖Function.uncurry p w‖ₑ ^ (3 / 2 : ℝ) := by
      rintro ⟨t, z⟩
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← Real.norm_eq_abs,
        ofReal_norm]
      rfl
    simp_rw [heq]
    have h1div_pos : (0 : ℝ) < 1 / (3 / 2 : ℝ) := by norm_num
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos h1div_pos] at hel
    exact lt_irrefl _ hel
  -- Iterated integral of `|p_h|^(3/2)` over `t ∈ I_σ`, `z ∈ ball x₀ R₀` is finite
  let J_harm_enn : ℝ≥0∞ :=
    ∫⁻ t in I_σ, ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_h t z| ^ (3 / 2 : ℝ))
  have hJ_harm_lt_top : J_harm_enn < ⊤ := by
    have hp_h_aemeas : AEMeasurable
        (fun w : ℝ × Space => ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ)))
        (volume.restrict (I_σ ×ˢ ball x₀ R₀)) := by
      have hc : ContinuousOn (fun w : ℝ × Space => |p_h w.1 w.2| ^ (3 / 2 : ℝ))
          (I_σ ×ˢ ball x₀ R₀) := by
        have hc0 : ContinuousOn (Function.uncurry p_h) (I_σ ×ˢ ball x₀ R₀) :=
          hp_h_smooth.continuousOn.mono (prod_mono hI_σ_sub Subset.rfl)
        exact (continuous_abs.comp_continuousOn hc0).rpow_const (fun _ _ => Or.inr (by norm_num))
      exact (hc.aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_ball)).aemeasurable.ennreal_ofReal
    have htonelli : J_harm_enn =
        ∫⁻ w in I_σ ×ˢ ball x₀ R₀, ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ)) :=
      (setLIntegral_prod_eq _ hp_h_aemeas).symm
    rw [htonelli]
    have hp_aemeas : AEMeasurable
        (fun w : ℝ × Space => ENNReal.ofReal (|p w.1 w.2| ^ (3 / 2 : ℝ)))
        (volume.restrict (I_σ ×ˢ ball x₀ R₀)) := by
      have hc : ContinuousOn (fun w : ℝ × Space => |p w.1 w.2| ^ (3 / 2 : ℝ))
          (I_σ ×ˢ ball x₀ R₀) := by
        have hc0 : ContinuousOn (Function.uncurry p) (I_σ ×ˢ ball x₀ R₀) :=
          hSol.pressure.continuousOn.mono
            (prod_mono hI_σ_sub (Subset.trans ball_subset_closedBall hcbR₀_Ω))
        exact (continuous_abs.comp_continuousOn hc0).rpow_const (fun _ _ => Or.inr (by norm_num))
      exact (hc.aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_ball)).aemeasurable.ennreal_ofReal
    have hpR_lint_lt_top :
        (∫⁻ w in I_σ ×ˢ ball x₀ R₀, ENNReal.ofReal (|p_Riesz w.1 w.2| ^ (3 / 2 : ℝ))) < ⊤ := by
      have h1 : (∫⁻ w in I_σ ×ˢ ball x₀ R₀, ENNReal.ofReal (|p_Riesz w.1 w.2| ^ (3 / 2 : ℝ))) ≤
          ∫⁻ t in I_σ, ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_Riesz t z| ^ (3 / 2 : ℝ)) :=
        setLIntegral_prod_le _
      have h2 : (∫⁻ t in I_σ, ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_Riesz t z| ^ (3 / 2 : ℝ))) ≤
          ENNReal.ofReal C_cz *
            ∫⁻ t in I_σ, ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (‖u t z‖ ^ 3) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        calc
          (∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_Riesz t z| ^ (3 / 2 : ℝ)))
              ≤ ∫⁻ z, ENNReal.ofReal (|p_Riesz t z| ^ (3 / 2 : ℝ)) :=
            setLIntegral_le_lintegral _ _
          _ ≤ ENNReal.ofReal C_cz * ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (‖u t z‖ ^ 3) :=
            hRiesz_cz (u t) x₀ R₀ hR₀_pos (hu_slice_cont_R₀ t (hI_σ_sub ht))
      have hu_aemeas : AEMeasurable
          (fun w : ℝ × Space => ENNReal.ofReal (‖u w.1 w.2‖ ^ 3))
          (volume.restrict (I_σ ×ˢ ball x₀ R₀)) := by
        have hc : ContinuousOn (fun w : ℝ × Space => ‖u w.1 w.2‖ ^ 3) (I_σ ×ˢ ball x₀ R₀) :=
          ((hSol.velocity.continuousOn.mono
            (prod_mono hI_σ_sub (Subset.trans ball_subset_closedBall hcbR₀_Ω))).norm).pow 3
        exact (hc.aestronglyMeasurable
          (measurableSet_Ioo.prod measurableSet_ball)).aemeasurable.ennreal_ofReal
      rw [← setLIntegral_prod_eq _ hu_aemeas] at h2
      have h3 : (∫⁻ w in I_σ ×ˢ ball x₀ R₀, ENNReal.ofReal (‖u w.1 w.2‖ ^ 3)) ≤
          ENNReal.ofReal (16 * Real.pi / 3 * K_u ^ 3 * R₀ ^ 3 * σ₀ ^ ((1 : ℝ) / 4)) := by
        apply lintegral_cyl_inv_sub_three_quarters x₀ hσ₀_pos hR₀_pos (by positivity)
        intro t ht y hy
        apply ENNReal.ofReal_le_ofReal
        have hy_d4 : y ∈ ball x₀ (d / 4) := hcbR₀_d4 (ball_subset_closedBall hy)
        have hu_le := hu_rate t ht y hy_d4
        calc
          ‖u t y‖ ^ 3 ≤ (K_u * (T - t) ^ (-(1 / 4 : ℝ))) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) hu_le 3
          _ = K_u ^ 3 * ((T - t) ^ (-(1 / 4 : ℝ))) ^ (3 : ℕ) := by ring
          _ = K_u ^ 3 * (T - t) ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast ((T - t) ^ _), ← Real.rpow_mul (sub_pos.mpr ht.2).le]
            norm_num
      exact lt_of_le_of_lt (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    have hpt_ph : ∀ w : ℝ × Space,
        ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ)) ≤
          ENNReal.ofReal 4 * (ENNReal.ofReal (|p w.1 w.2| ^ (3 / 2 : ℝ)) +
            ENNReal.ofReal (|p_Riesz w.1 w.2| ^ (3 / 2 : ℝ))) := by
      intro w
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_rpow_three_halves_le (p w.1 w.2) (p_Riesz w.1 w.2))
    calc
      (∫⁻ w in I_σ ×ˢ ball x₀ R₀, ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ)))
          ≤ ∫⁻ w in I_σ ×ˢ ball x₀ R₀, ENNReal.ofReal 4 *
              (ENNReal.ofReal (|p w.1 w.2| ^ (3 / 2 : ℝ)) +
                ENNReal.ofReal (|p_Riesz w.1 w.2| ^ (3 / 2 : ℝ))) :=
        lintegral_mono hpt_ph
      _ = ENNReal.ofReal 4 *
            ((∫⁻ w in I_σ ×ˢ ball x₀ R₀, ENNReal.ofReal (|p w.1 w.2| ^ (3 / 2 : ℝ))) +
              (∫⁻ w in I_σ ×ˢ ball x₀ R₀, ENNReal.ofReal (|p_Riesz w.1 w.2| ^ (3 / 2 : ℝ)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hp_aemeas]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨hp_lint_lt_top, hpR_lint_lt_top⟩)
  let M_harm : ℝ := J_harm_enn.toReal
  have hM_harm_nn : 0 ≤ M_harm := ENNReal.toReal_nonneg
  have hJ_harm_eq : J_harm_enn = ENNReal.ofReal M_harm :=
    (ENNReal.ofReal_toReal hJ_harm_lt_top.ne).symm
  -- Part 3: Choose small `ρ > 0` so both rescaled `L³` velocity and `L^(3/2)` pressure norms
  -- are each at most `ε_js / 2`.
  let C_vel : ℝ := 16 * Real.pi / 3 * K_u ^ 3
  let C_pnear : ℝ := C_cz * (128 * Real.pi / 3 * K_u ^ 3)
  let C_pfar_pt : ℝ := C_ker * K_u ^ 2 * (32 * Real.pi / 3)
  let C_pfar : ℝ := 16 * Real.pi / 3 * C_pfar_pt ^ (3 / 2 : ℝ)
  let C_pharm : ℝ := 4 * Real.pi / 3 * C_harm * R₀⁻¹ ^ 3 * M_harm
  let C_p_tot : ℝ := 9 * (C_pnear + C_pfar + C_pharm)
  have hC_vel_pos : 0 < C_vel := by dsimp [C_vel]; positivity
  have hC_pnear_pos : 0 < C_pnear := by dsimp [C_pnear]; positivity
  have hC_pfar_pt_pos : 0 < C_pfar_pt := by dsimp [C_pfar_pt]; positivity
  have hC_pfar_pos : 0 < C_pfar := by
    dsimp [C_pfar]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hC_pfar_pt_pos _)
  have hC_pharm_nn : 0 ≤ C_pharm := by dsimp [C_pharm]; positivity
  have hC_p_tot_pos : 0 < C_p_tot := by
    dsimp [C_p_tot]
    linarith
  -- Pick `ρ > 0` with `ρ < min 1 (min (R₀ / 2) (Real.sqrt σ₀))` and small enough for `ε_js`
  let η_u : ℝ := (ε_js / 2) ^ 3 / (4 * C_vel)
  let η_p : ℝ := (ε_js / 2) ^ (3 / 2 : ℝ) / (4 * C_p_tot)
  have hη_u_pos : 0 < η_u := by dsimp [η_u]; positivity
  have hη_p_pos : 0 < η_p := by dsimp [η_p]; positivity
  let ρ_max : ℝ := min (1 / 2) (min (R₀ / 3) (min (Real.sqrt σ₀ / 2) (min η_u η_p)))
  have hρ_max_pos : 0 < ρ_max := by
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min ?_ (lt_min hη_u_pos hη_p_pos)))
    exact div_pos (Real.sqrt_pos.mpr hσ₀_pos) (by norm_num)
  let ρ : ℝ := ρ_max
  have hρ_pos : 0 < ρ := hρ_max_pos
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h2ρ_lt_R₀ : 2 * ρ < R₀ := by
    have : ρ ≤ R₀ / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hρ2_lt_σ₀ : ρ ^ 2 < σ₀ := by
    have hle : ρ ≤ Real.sqrt σ₀ / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hsq : ρ ^ 2 ≤ σ₀ / 4 := by
      calc
        ρ ^ 2 ≤ (Real.sqrt σ₀ / 2) ^ 2 := pow_le_pow_left₀ hρ_pos.le hle 2
        _ = σ₀ / 4 := by rw [div_pow, Real.sq_sqrt hσ₀_pos.le]; norm_num
    linarith
  have hρ_le_ηu : ρ ≤ η_u :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hρ_le_ηp : ρ ≤ η_p :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hρ_th_le_ρ : ρ ^ (3 / 2 : ℝ) ≤ ρ := by
    calc
      ρ ^ (3 / 2 : ℝ) ≤ ρ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt1.le (by norm_num)
      _ = ρ := Real.rpow_one ρ
  have hρ2_lt_τ : ρ ^ 2 < τ := lt_trans hρ2_lt_σ₀ hσ₀_lt_τ
  have hcbρ_Ω : closedBall x₀ ρ ⊆ Ω :=
    Subset.trans (closedBall_subset_closedBall (by linarith)) hcbR₀_Ω
  have hI_ρ_sub_σ : Ioo (T - ρ ^ 2) T ⊆ I_σ := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  -- Velocity `L³` integral bound on `(T - ρ², T) × B_ρ(x₀)`: `≤ C_vel * ρ^(7/2)`
  let B_u : ℝ := C_vel * ρ ^ (7 / 2 : ℝ)
  have hBu_nn : 0 ≤ B_u := by dsimp [B_u]; positivity
  have hBu_est :
      (∫⁻ w in Ioo (T - ρ ^ 2) T ×ˢ ball x₀ ρ, ENNReal.ofReal (‖u w.1 w.2‖ ^ 3)) ≤
        ENNReal.ofReal B_u := by
    have h1 := lintegral_cyl_inv_sub_three_quarters (T := T) (σ := ρ ^ 2) (r_ball := ρ)
      (M := K_u ^ 3) x₀ (sq_pos_of_pos hρ_pos) hρ_pos (by positivity)
      (fun w => ENNReal.ofReal (‖u w.1 w.2‖ ^ 3)) (by
        intro t ht y hy
        apply ENNReal.ofReal_le_ofReal
        have hy_d4 : y ∈ ball x₀ (d / 4) :=
          hcbR₀_d4 (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))
        have hu_le := hu_rate t (hI_ρ_sub_σ ht) y hy_d4
        calc
          ‖u t y‖ ^ 3 ≤ (K_u * (T - t) ^ (-(1 / 4 : ℝ))) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) hu_le 3
          _ = K_u ^ 3 * ((T - t) ^ (-(1 / 4 : ℝ))) ^ (3 : ℕ) := by ring
          _ = K_u ^ 3 * (T - t) ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast ((T - t) ^ _), ← Real.rpow_mul (sub_pos.mpr ht.2).le]
            norm_num)
    refine h1.trans_eq ?_
    congr 1
    dsimp [B_u, C_vel]
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ_pos.le]
    have h12 : (2 : ℕ) * ((1 : ℝ) / 4) = (1 / 2 : ℝ) := by norm_num
    rw [h12]
    have hpow72 : ρ ^ 3 * ρ ^ (1 / 2 : ℝ) = ρ ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ_pos]
      norm_num
    rw [mul_assoc (16 * Real.pi / 3 * K_u ^ 3), hpow72]
  -- Pressure decomposition and `L^(3/2)` bound on `(T - ρ², T) × B_ρ(x₀)`
  obtain ⟨hp_far_smooth, hp_split_2ρ⟩ :=
    hRiesz_ext_split u Ω (Ioo (T - τ) T) hΩ isOpen_Ioo hSol.velocity x₀ R₀ ρ hρ_pos h2ρ_lt_R₀ hcbR₀_Ω
  let p_far : ℝ → Space → ℝ := fun t y => RieszP (u t) (ball x₀ R₀ \ ball x₀ (2 * ρ)) y
  let c_ρ : ℝ → ℝ := fun t => p_far t x₀
  have hc_ρ_smooth : ContDiffOn ℝ ∞ c_ρ (Ioo (T - τ) T) := by
    have hx₀_2ρ : x₀ ∈ ball x₀ (2 * ρ) := mem_ball_self (by positivity)
    exact hp_far_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun t ht => ⟨ht, hx₀_2ρ⟩)
  let p_near : ℝ → Space → ℝ := fun t y => RieszP (u t) (ball x₀ (2 * ρ)) y
  -- Joint measurability of `p_near`, `p_far - c_ρ`, and `p_h` on `(T - ρ², T) × B_ρ(x₀)`
  let Q_ρ : Set (ℝ × Space) := Ioo (T - ρ ^ 2) T ×ˢ ball x₀ ρ
  have hQ_ρ_meas : MeasurableSet Q_ρ := measurableSet_Ioo.prod measurableSet_ball
  have hp_near_cont : ContinuousOn (Function.uncurry p_near) Q_ρ := by
    have hdiff_eq : EqOn (Function.uncurry p_near)
        (fun w : ℝ × Space => p_Riesz w.1 w.2 - p_far w.1 w.2)
        (Ioo (T - τ) T ×ˢ ball x₀ (2 * ρ)) := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      dsimp [Function.uncurry, p_near, p_Riesz, p_far]
      linarith [hp_split_2ρ t ht y hy]
    have hQ_sub : Q_ρ ⊆ Ioo (T - τ) T ×ˢ ball x₀ (2 * ρ) :=
      prod_mono (Subset.trans hI_ρ_sub_σ hI_σ_sub) (ball_subset_ball (by linarith))
    have hcR : ContinuousOn (Function.uncurry p_Riesz) (Ioo (T - τ) T ×ˢ ball x₀ (2 * ρ)) :=
      hp_Riesz_smooth.continuousOn.mono (prod_mono Subset.rfl (ball_subset_ball h2ρ_lt_R₀.le))
    have hcf : ContinuousOn (Function.uncurry p_far) (Ioo (T - τ) T ×ˢ ball x₀ (2 * ρ)) :=
      hp_far_smooth.continuousOn
    exact ((hcR.sub hcf).congr hdiff_eq).mono hQ_sub
  have hp_near_aemeas : AEMeasurable
      (fun w : ℝ × Space => ENNReal.ofReal (|p_near w.1 w.2| ^ (3 / 2 : ℝ)))
      (volume.restrict Q_ρ) :=
    (((continuous_abs.comp_continuousOn hp_near_cont).rpow_const
      (fun _ _ => Or.inr (by norm_num))).aestronglyMeasurable hQ_ρ_meas).aemeasurable.ennreal_ofReal
  have hp_fardiff_aemeas : AEMeasurable
      (fun w : ℝ × Space => ENNReal.ofReal (|p_far w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ)))
      (volume.restrict Q_ρ) := by
    have hQ_sub : Q_ρ ⊆ Ioo (T - τ) T ×ˢ ball x₀ (2 * ρ) :=
      prod_mono (Subset.trans hI_ρ_sub_σ hI_σ_sub) (ball_subset_ball (by linarith))
    have hcf : ContinuousOn (Function.uncurry p_far) Q_ρ :=
      hp_far_smooth.continuousOn.mono hQ_sub
    have hcc : ContinuousOn (fun w : ℝ × Space => c_ρ w.1) Q_ρ :=
      hc_ρ_smooth.continuousOn.comp continuous_fst.continuousOn
        (fun w hw => (hI_σ_sub (hI_ρ_sub_σ hw.1)))
    exact (((continuous_abs.comp_continuousOn (hcf.sub hcc)).rpow_const
      (fun _ _ => Or.inr (by norm_num))).aestronglyMeasurable hQ_ρ_meas).aemeasurable.ennreal_ofReal
  -- (a) Near-field pressure integral `≤ C_pnear * ρ^(7/2)`
  have hp_near_est :
      (∫⁻ w in Q_ρ, ENNReal.ofReal (|p_near w.1 w.2| ^ (3 / 2 : ℝ))) ≤
        ENNReal.ofReal (C_pnear * ρ ^ (7 / 2 : ℝ)) := by
    have h1 : (∫⁻ w in Q_ρ, ENNReal.ofReal (|p_near w.1 w.2| ^ (3 / 2 : ℝ))) ≤
        ∫⁻ t in Ioo (T - ρ ^ 2) T, ∫⁻ y in ball x₀ ρ,
          ENNReal.ofReal (|p_near t y| ^ (3 / 2 : ℝ)) :=
      setLIntegral_prod_le _
    have h2 : (∫⁻ t in Ioo (T - ρ ^ 2) T, ∫⁻ y in ball x₀ ρ,
          ENNReal.ofReal (|p_near t y| ^ (3 / 2 : ℝ))) ≤
        ENNReal.ofReal C_cz *
          ∫⁻ t in Ioo (T - ρ ^ 2) T, ∫⁻ y in ball x₀ (2 * ρ), ENNReal.ofReal (‖u t y‖ ^ 3) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hcont_2ρ : ContinuousOn (u t) (closedBall x₀ (2 * ρ)) :=
        (hu_slice_cont_R₀ t (hI_σ_sub (hI_ρ_sub_σ ht))).mono
          (closedBall_subset_closedBall h2ρ_lt_R₀.le)
      calc
        (∫⁻ y in ball x₀ ρ, ENNReal.ofReal (|p_near t y| ^ (3 / 2 : ℝ)))
            ≤ ∫⁻ y, ENNReal.ofReal (|p_near t y| ^ (3 / 2 : ℝ)) :=
          setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal C_cz * ∫⁻ y in ball x₀ (2 * ρ), ENNReal.ofReal (‖u t y‖ ^ 3) :=
          hRiesz_cz (u t) x₀ (2 * ρ) (by positivity) hcont_2ρ
    have hu_2ρ_aemeas : AEMeasurable
        (fun w : ℝ × Space => ENNReal.ofReal (‖u w.1 w.2‖ ^ 3))
        (volume.restrict (Ioo (T - ρ ^ 2) T ×ˢ ball x₀ (2 * ρ))) := by
      have hc : ContinuousOn (fun w : ℝ × Space => ‖u w.1 w.2‖ ^ 3)
          (Ioo (T - ρ ^ 2) T ×ˢ ball x₀ (2 * ρ)) :=
        ((hSol.velocity.continuousOn.mono
          (prod_mono (Subset.trans hI_ρ_sub_σ hI_σ_sub)
            (Subset.trans (ball_subset_ball h2ρ_lt_R₀.le)
              (Subset.trans ball_subset_closedBall hcbR₀_Ω)))).norm).pow 3
      exact (hc.aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_ball)).aemeasurable.ennreal_ofReal
    rw [← setLIntegral_prod_eq _ hu_2ρ_aemeas] at h2
    have h3 : (∫⁻ w in Ioo (T - ρ ^ 2) T ×ˢ ball x₀ (2 * ρ), ENNReal.ofReal (‖u w.1 w.2‖ ^ 3)) ≤
        ENNReal.ofReal (16 * Real.pi / 3 * K_u ^ 3 * (2 * ρ) ^ 3 * (ρ ^ 2) ^ ((1 : ℝ) / 4)) := by
      apply lintegral_cyl_inv_sub_three_quarters x₀ (sq_pos_of_pos hρ_pos)
        (by positivity) (by positivity)
      intro t ht y hy
      apply ENNReal.ofReal_le_ofReal
      have hy_d4 : y ∈ ball x₀ (d / 4) :=
        hcbR₀_d4 (ball_subset_closedBall (ball_subset_ball h2ρ_lt_R₀.le hy))
      have hu_le := hu_rate t (hI_ρ_sub_σ ht) y hy_d4
      calc
        ‖u t y‖ ^ 3 ≤ (K_u * (T - t) ^ (-(1 / 4 : ℝ))) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hu_le 3
        _ = K_u ^ 3 * ((T - t) ^ (-(1 / 4 : ℝ))) ^ (3 : ℕ) := by ring
        _ = K_u ^ 3 * (T - t) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast ((T - t) ^ _), ← Real.rpow_mul (sub_pos.mpr ht.2).le]
          norm_num
    refine (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))).trans_eq ?_
    rw [← ENNReal.ofReal_mul hC_cz_pos.le]
    congr 1
    dsimp [C_pnear]
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ_pos.le]
    have h12 : (2 : ℕ) * ((1 : ℝ) / 4) = (1 / 2 : ℝ) := by norm_num
    rw [h12]
    have h2ρ3 : (2 * ρ) ^ 3 = 8 * ρ ^ 3 := by ring
    have hpow72 : ρ ^ 3 * ρ ^ (1 / 2 : ℝ) = ρ ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ_pos]
      norm_num
    rw [h2ρ3]
    calc
      C_cz * (16 * Real.pi / 3 * K_u ^ 3 * (8 * ρ ^ 3) * ρ ^ (1 / 2 : ℝ))
          = C_cz * (128 * Real.pi / 3 * K_u ^ 3) * (ρ ^ 3 * ρ ^ (1 / 2 : ℝ)) := by ring
      _ = C_cz * (128 * Real.pi / 3 * K_u ^ 3) * ρ ^ (7 / 2 : ℝ) := by rw [hpow72]
  -- (b) Far-field pressure difference integral `≤ C_pfar * ρ^(7/2)`
  have hp_far_est :
      (∫⁻ w in Q_ρ, ENNReal.ofReal (|p_far w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ))) ≤
        ENNReal.ofReal (C_pfar * ρ ^ (7 / 2 : ℝ)) := by
    have hpt_far : ∀ t ∈ Ioo (T - ρ ^ 2) T, ∀ y ∈ ball x₀ ρ,
        ENNReal.ofReal (|p_far t y - c_ρ t| ^ (3 / 2 : ℝ)) ≤
          ENNReal.ofReal (C_pfar_pt ^ (3 / 2 : ℝ) * (T - t) ^ (-(3 / 4 : ℝ))) := by
      intro t ht y hy
      have ht_σ := hI_ρ_sub_σ ht
      have ht_pos : 0 < T - t := sub_pos.mpr ht.2
      have hker_le := hRiesz_ker (u t) x₀ R₀ ρ hρ_pos h2ρ_lt_R₀
        (hu_slice_cont_R₀ t (hI_σ_sub ht_σ)) y hy
      have hker_ann :
          (∫⁻ z in ball x₀ R₀ \ ball x₀ (2 * ρ),
              ENNReal.ofReal (‖u t z‖ ^ 2 * ‖z - x₀‖⁻¹ ^ 4)) ≤
            ENNReal.ofReal (K_u ^ 2 * (T - t) ^ (-(1 / 2 : ℝ))) *
              ENNReal.ofReal (32 * Real.pi / (3 * ρ)) := by
        have hpt_z : ∀ z ∈ ball x₀ R₀ \ ball x₀ (2 * ρ),
            ENNReal.ofReal (‖u t z‖ ^ 2 * ‖z - x₀‖⁻¹ ^ 4) ≤
              ENNReal.ofReal (K_u ^ 2 * (T - t) ^ (-(1 / 2 : ℝ))) *
                ENNReal.ofReal (‖z - x₀‖⁻¹ ^ 4) := by
          intro z ⟨hzR₀, _⟩
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hz_d4 : z ∈ ball x₀ (d / 4) := hcbR₀_d4 (ball_subset_closedBall hzR₀)
          have hu_le := hu_rate t ht_σ z hz_d4
          calc
            ‖u t z‖ ^ 2 ≤ (K_u * (T - t) ^ (-(1 / 4 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hu_le 2
            _ = K_u ^ 2 * ((T - t) ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) := by ring
            _ = K_u ^ 2 * (T - t) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast ((T - t) ^ _), ← Real.rpow_mul ht_pos.le]
              norm_num
        calc
          (∫⁻ z in ball x₀ R₀ \ ball x₀ (2 * ρ),
              ENNReal.ofReal (‖u t z‖ ^ 2 * ‖z - x₀‖⁻¹ ^ 4))
              ≤ ∫⁻ z in ball x₀ R₀ \ ball x₀ (2 * ρ),
                  ENNReal.ofReal (K_u ^ 2 * (T - t) ^ (-(1 / 2 : ℝ))) *
                    ENNReal.ofReal (‖z - x₀‖⁻¹ ^ 4) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with z hz
            exact hpt_z z hz
          _ = ENNReal.ofReal (K_u ^ 2 * (T - t) ^ (-(1 / 2 : ℝ))) *
                ∫⁻ z in ball x₀ R₀ \ ball x₀ (2 * ρ), ENNReal.ofReal (‖z - x₀‖⁻¹ ^ 4) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (K_u ^ 2 * (T - t) ^ (-(1 / 2 : ℝ))) *
                ENNReal.ofReal (32 * Real.pi / (3 * ρ)) :=
            mul_le_mul_of_nonneg_left
              (lintegral_inv_dist_pow_four_annulus x₀ R₀ hρ_pos) (by positivity)
      have htot_enn :
          ENNReal.ofReal |p_far t y - c_ρ t| ≤
            ENNReal.ofReal (C_pfar_pt * (T - t) ^ (-(1 / 2 : ℝ))) := by
        calc
          ENNReal.ofReal |p_far t y - c_ρ t|
              ≤ ENNReal.ofReal (C_ker * ρ) *
                  (ENNReal.ofReal (K_u ^ 2 * (T - t) ^ (-(1 / 2 : ℝ))) *
                    ENNReal.ofReal (32 * Real.pi / (3 * ρ))) :=
            hker_le.trans (mul_le_mul_of_nonneg_left hker_ann (by positivity))
          _ = ENNReal.ofReal (C_pfar_pt * (T - t) ^ (-(1 / 2 : ℝ))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [C_pfar_pt]
            field_simp [hρ_pos.ne']
      have htot_real : |p_far t y - c_ρ t| ≤ C_pfar_pt * (T - t) ^ (-(1 / 2 : ℝ)) := by
        have hnn : 0 ≤ C_pfar_pt * (T - t) ^ (-(1 / 2 : ℝ)) := by
          dsimp [C_pfar_pt]; positivity
        exact (ENNReal.ofReal_le_ofReal_iff hnn).mp htot_enn
      apply ENNReal.ofReal_le_ofReal
      calc
        |p_far t y - c_ρ t| ^ (3 / 2 : ℝ)
            ≤ (C_pfar_pt * (T - t) ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) htot_real (by norm_num)
        _ = C_pfar_pt ^ (3 / 2 : ℝ) * (T - t) ^ (-(3 / 4 : ℝ)) := by
          have hcpt_nn : 0 ≤ C_pfar_pt := by dsimp [C_pfar_pt]; positivity
          rw [Real.mul_rpow hcpt_nn (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
          norm_num
    have h1 := lintegral_cyl_inv_sub_three_quarters (T := T) (σ := ρ ^ 2) (r_ball := ρ)
      (M := C_pfar_pt ^ (3 / 2 : ℝ)) x₀ (sq_pos_of_pos hρ_pos) hρ_pos
      (by dsimp [C_pfar_pt]; positivity)
      (fun w => ENNReal.ofReal (|p_far w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ))) hpt_far
    refine h1.trans_eq ?_
    congr 1
    dsimp [C_pfar]
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ_pos.le]
    have h12 : (2 : ℕ) * ((1 : ℝ) / 4) = (1 / 2 : ℝ) := by norm_num
    rw [h12]
    have hpow72 : ρ ^ 3 * ρ ^ (1 / 2 : ℝ) = ρ ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ_pos]
      norm_num
    rw [mul_assoc (16 * Real.pi / 3 * C_pfar_pt ^ (3 / 2 : ℝ)), hpow72]
  -- (c) Harmonic remainder integral `≤ C_pharm * ρ³`
  have hp_harm_est :
      (∫⁻ w in Q_ρ, ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ))) ≤
        ENNReal.ofReal (C_pharm * ρ ^ 3) := by
    have h1 : (∫⁻ w in Q_ρ, ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ))) ≤
        ∫⁻ t in Ioo (T - ρ ^ 2) T, ∫⁻ y in ball x₀ ρ,
          ENNReal.ofReal (|p_h t y| ^ (3 / 2 : ℝ)) :=
      setLIntegral_prod_le _
    have hslice : ∀ t ∈ Ioo (T - ρ ^ 2) T,
        (∫⁻ y in ball x₀ ρ, ENNReal.ofReal (|p_h t y| ^ (3 / 2 : ℝ))) ≤
          ENNReal.ofReal (4 * Real.pi / 3 * C_harm * R₀⁻¹ ^ 3 * ρ ^ 3) *
            ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_h t z| ^ (3 / 2 : ℝ)) := by
      intro t ht
      have ht_I : t ∈ Ioo (T - τ) T := hI_σ_sub (hI_ρ_sub_σ ht)
      have hph_t_c2 : ContDiffOn ℝ 2 (p_h t) (ball x₀ R₀) := by
        have hinf : ContDiffOn ℝ ∞ (p_h t) (ball x₀ R₀) :=
          hp_h_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
            (fun z hz => ⟨ht_I, hz⟩)
        exact hinf.of_le (by simp)
      have hph_t_lap : ∀ z ∈ ball x₀ R₀, lap (p_h t) z = 0 :=
        hRiesz_harm u p Ω (Ioo (T - τ) T) hΩ isOpen_Ioo hSol x₀ R₀ hR₀_pos hcbR₀_Ω t ht_I
      have hpt_y : ∀ y ∈ ball x₀ ρ,
          ENNReal.ofReal (|p_h t y| ^ (3 / 2 : ℝ)) ≤
            ENNReal.ofReal (C_harm * R₀⁻¹ ^ 3) *
              ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_h t z| ^ (3 / 2 : ℝ)) := by
        intro y hy
        exact hHarm_est x₀ R₀ hR₀_pos (p_h t) hph_t_c2 hph_t_lap y
          (ball_subset_ball (by linarith) hy)
      calc
        (∫⁻ y in ball x₀ ρ, ENNReal.ofReal (|p_h t y| ^ (3 / 2 : ℝ)))
            ≤ ∫⁻ _y in ball x₀ ρ,
                ENNReal.ofReal (C_harm * R₀⁻¹ ^ 3) *
                  ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_h t z| ^ (3 / 2 : ℝ)) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          exact hpt_y y hy
        _ = (ENNReal.ofReal (C_harm * R₀⁻¹ ^ 3) *
              ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_h t z| ^ (3 / 2 : ℝ))) *
              volume (ball x₀ ρ) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
        _ = ENNReal.ofReal (4 * Real.pi / 3 * C_harm * R₀⁻¹ ^ 3 * ρ ^ 3) *
              ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_h t z| ^ (3 / 2 : ℝ)) := by
          rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hρ_pos.le 3,
            ← ENNReal.ofReal_mul (by positivity), mul_comm _ (ENNReal.ofReal (ρ ^ 3 * _)),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
    calc
      (∫⁻ w in Q_ρ, ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ)))
          ≤ ∫⁻ t in Ioo (T - ρ ^ 2) T,
              ENNReal.ofReal (4 * Real.pi / 3 * C_harm * R₀⁻¹ ^ 3 * ρ ^ 3) *
                ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_h t z| ^ (3 / 2 : ℝ)) := by
        refine h1.trans (lintegral_mono_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hslice t ht
      _ = ENNReal.ofReal (4 * Real.pi / 3 * C_harm * R₀⁻¹ ^ 3 * ρ ^ 3) *
            ∫⁻ t in Ioo (T - ρ ^ 2) T,
              ∫⁻ z in ball x₀ R₀, ENNReal.ofReal (|p_h t z| ^ (3 / 2 : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 * Real.pi / 3 * C_harm * R₀⁻¹ ^ 3 * ρ ^ 3) * J_harm_enn :=
        mul_le_mul_of_nonneg_left (lintegral_mono_set hI_ρ_sub_σ) (by positivity)
      _ = ENNReal.ofReal (C_pharm * ρ ^ 3) := by
        rw [hJ_harm_eq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [C_pharm]
        ring
  -- Combine all three pressure bounds on `Q_ρ`: `B_p = C_p_tot * ρ^3` (since `ρ^(7/2) ≤ ρ^3`)
  let B_p : ℝ := C_p_tot * ρ ^ 3
  have hBp_nn : 0 ≤ B_p := by dsimp [B_p]; positivity
  have hρ72_le_ρ3 : ρ ^ (7 / 2 : ℝ) ≤ ρ ^ 3 := by
    rw [← Real.rpow_natCast ρ 3]
    exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt1.le (by norm_num)
  have hBp_est :
      (∫⁻ w in Q_ρ, ENNReal.ofReal (|p w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ))) ≤
        ENNReal.ofReal B_p := by
    have hpt_split : ∀ w ∈ Q_ρ,
        ENNReal.ofReal (|p w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ)) ≤
          ENNReal.ofReal 9 *
            (ENNReal.ofReal (|p_near w.1 w.2| ^ (3 / 2 : ℝ)) +
              ENNReal.ofReal (|p_far w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ)) +
              ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ))) := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      have ht_I : t ∈ Ioo (T - τ) T := hI_σ_sub (hI_ρ_sub_σ ht)
      have hy_2ρ : y ∈ ball x₀ (2 * ρ) := ball_subset_ball (by linarith) hy
      have hdecomp : p t y - c_ρ t = p_near t y + (p_far t y - c_ρ t) + p_h t y := by
        dsimp [p_near, p_far, p_h, p_Riesz]
        linarith [hp_split_2ρ t ht_I y hy_2ρ]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num), hdecomp]
      exact ENNReal.ofReal_le_ofReal
        (abs_add_three_rpow_three_halves_le (p_near t y) (p_far t y - c_ρ t) (p_h t y))
    calc
      (∫⁻ w in Q_ρ, ENNReal.ofReal (|p w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ)))
          ≤ ∫⁻ w in Q_ρ, ENNReal.ofReal 9 *
              (ENNReal.ofReal (|p_near w.1 w.2| ^ (3 / 2 : ℝ)) +
                ENNReal.ofReal (|p_far w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ)) +
                ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ))) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hQ_ρ_meas] with w hw
        exact hpt_split w hw
      _ = ENNReal.ofReal 9 *
            ((∫⁻ w in Q_ρ, ENNReal.ofReal (|p_near w.1 w.2| ^ (3 / 2 : ℝ))) +
              (∫⁻ w in Q_ρ, ENNReal.ofReal (|p_far w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ))) +
              (∫⁻ w in Q_ρ, ENNReal.ofReal (|p_h w.1 w.2| ^ (3 / 2 : ℝ)))) := by
        have h12_aemeas : AEMeasurable
            (fun w : ℝ × Space => ENNReal.ofReal (|p_near w.1 w.2| ^ (3 / 2 : ℝ)) +
              ENNReal.ofReal (|p_far w.1 w.2 - c_ρ w.1| ^ (3 / 2 : ℝ)))
            (volume.restrict Q_ρ) := hp_near_aemeas.add hp_fardiff_aemeas
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' h12_aemeas,
          lintegral_add_left' hp_near_aemeas]
      _ ≤ ENNReal.ofReal 9 *
            (ENNReal.ofReal (C_pnear * ρ ^ (7 / 2 : ℝ)) +
              ENNReal.ofReal (C_pfar * ρ ^ (7 / 2 : ℝ)) +
              ENNReal.ofReal (C_pharm * ρ ^ 3)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hp_near_est hp_far_est) hp_harm_est) (by positivity)
      _ ≤ ENNReal.ofReal B_p := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        dsimp [B_p, C_p_tot]
        nlinarith
  -- Part 4: Apply `JiaSverak21` on cylinders of radius `ρ / 2` centered at `x₀` and ending at
  -- any `t₀ ∈ Ioo (T - ρ² / 2) T` to bound `‖u t₀ y‖ ≤ 2 * C_js / ρ` on `ball x₀ (ρ / 4)`.
  have hspeed_bound : ∀ t₀ ∈ Ioo (T - ρ ^ 2 / 2) T, ∀ y ∈ ball x₀ (ρ / 4),
      ‖u t₀ y‖ ≤ 2 * C_js / ρ := by
    intro t₀ ht₀ y hy
    let r : ℝ := ρ / 2
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hball_r : closedBall x₀ r ⊆ Ω :=
      Subset.trans (closedBall_subset_closedBall (by dsimp [r]; linarith)) hcbρ_Ω
    have htime_r : Icc (t₀ - r ^ 2) t₀ ⊆ Ioo (T - τ) T := by
      intro s hs
      dsimp [r] at hs
      exact ⟨by nlinarith [ht₀.1, hs.1, hρ2_lt_τ], lt_of_le_of_lt hs.2 ht₀.2⟩
    let v := rescaleVel u t₀ x₀ r
    let p_tilde := rescalePres p c_ρ t₀ x₀ r
    have hv_sm : smooth v (closedBall 0 1) (Icc (-1) 0) :=
      smooth_rescaleVel hSol.velocity hr_pos hball_r htime_r
    have hp_sm : smooth p_tilde (closedBall 0 1) (Icc (-1) 0) :=
      smooth_rescalePres hSol.pressure hc_ρ_smooth hr_pos hball_r htime_r
    have hdrift : driftEquation v 0 p_tilde :=
      driftEquation_rescale hΩ isOpen_Ioo hSol c_ρ hr_pos hball_r htime_r
    have hv_norm_le : cylNorm v 3 ≤ ε_js / 2 := by
      have h1 := cylNorm_rescaleVel_le hSol.velocity hρ_pos hρ2_lt_τ hcbρ_Ω ht₀ hBu_nn hBu_est
      have hprod_le : 4 * ρ⁻¹ ^ 2 * B_u ≤ (ε_js / 2) ^ 3 := by
        dsimp [B_u]
        have hpow_simp : 4 * ρ⁻¹ ^ 2 * (C_vel * ρ ^ (7 / 2 : ℝ)) =
            4 * C_vel * ρ ^ (3 / 2 : ℝ) := by
          have h72 : ρ ^ (7 / 2 : ℝ) = ρ ^ 2 * ρ ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ_pos]
            norm_num
          rw [h72]
          field_simp [hρ_pos.ne']
        rw [hpow_simp]
        calc
          4 * C_vel * ρ ^ (3 / 2 : ℝ) ≤ 4 * C_vel * ρ :=
            mul_le_mul_of_nonneg_left hρ_th_le_ρ (by positivity)
          _ ≤ 4 * C_vel * η_u := mul_le_mul_of_nonneg_left hρ_le_ηu (by positivity)
          _ = (ε_js / 2) ^ 3 := by
            dsimp [η_u]
            field_simp [hC_vel_pos.ne']
      calc
        cylNorm v 3 ≤ (4 * ρ⁻¹ ^ 2 * B_u) ^ ((1 : ℝ) / 3) := h1
        _ ≤ ((ε_js / 2) ^ 3) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hprod_le (by norm_num)
        _ = ε_js / 2 := by
          rw [← Real.rpow_natCast (ε_js / 2) 3, ← Real.rpow_mul (by positivity)]
          norm_num
    have hp_norm_le : cylNorm p_tilde (3 / 2) ≤ ε_js / 2 := by
      have h1 := cylNorm_rescalePres_le hSol.pressure hc_ρ_smooth hρ_pos hρ2_lt_τ hcbρ_Ω
        ht₀ hBp_nn hBp_est
      have hprod_le : 4 * ρ⁻¹ ^ 2 * B_p ≤ (ε_js / 2) ^ (3 / 2 : ℝ) := by
        dsimp [B_p]
        have hpow_simp : 4 * ρ⁻¹ ^ 2 * (C_p_tot * ρ ^ 3) = 4 * C_p_tot * ρ := by
          field_simp [hρ_pos.ne']
        rw [hpow_simp]
        calc
          4 * C_p_tot * ρ ≤ 4 * C_p_tot * η_p :=
            mul_le_mul_of_nonneg_left hρ_le_ηp (by positivity)
          _ = (ε_js / 2) ^ (3 / 2 : ℝ) := by
            dsimp [η_p]
            field_simp [hC_p_tot_pos.ne']
      calc
        cylNorm p_tilde (3 / 2) ≤ (4 * ρ⁻¹ ^ 2 * B_p) ^ ((2 : ℝ) / 3) := h1
        _ ≤ ((ε_js / 2) ^ (3 / 2 : ℝ)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hprod_le (by norm_num)
        _ = ε_js / 2 := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
    have hsmall_js : cylNorm v 3 + cylNorm p_tilde (3 / 2) + cylNorm (0 : Velocity) 6 ≤ ε_js := by
      rw [cylNorm_zero_drift]
      linarith
    let z : Space := r⁻¹ • (y - x₀)
    have hz_ball : z ∈ ball (0 : Space) (1 / 2) := by
      rw [mem_ball, dist_zero_right]
      dsimp [z, r]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      have hy_dist : ‖y - x₀‖ < ρ / 4 := by simpa [mem_ball, dist_eq_norm] using hy
      have h1 : (ρ / 2)⁻¹ * ‖y - x₀‖ < (ρ / 2)⁻¹ * (ρ / 4) :=
        mul_lt_mul_of_pos_left hy_dist (inv_pos.mpr hr_pos)
      have h2 : (ρ / 2)⁻¹ * (ρ / 4) = (1 / 2 : ℝ) := by field_simp [hρ_pos.ne']; ring
      exact h1.trans_eq h2
    have hjs_pt := hJS_bound v 0 p_tilde hv_sm smooth_zero_vel hp_sm hdrift hsmall_js
      0 ⟨by norm_num, le_rfl⟩ z hz_ball
    have hv0z : v 0 z = r • u t₀ y := by
      dsimp [v, rescaleVel, z]
      simp [smul_smul, mul_inv_cancel₀ hr_pos.ne']
    rw [hv0z, norm_smul, Real.norm_of_nonneg hr_pos.le] at hjs_pt
    dsimp [r] at hjs_pt
    rw [le_div_iff₀ hρ_pos]
    linarith
  -- Contradict `singular u Ω (Ioo (T - τ) T) T x₀` at radius `ρ / 4` and speed `2 * C_js / ρ`
  rcases hSing.2 (ρ / 4) (by positivity) (2 * C_js / ρ) with
    ⟨t_s, ⟨_ht_s_I, ht_s_r⟩, y_s, ⟨_hy_s_Ω, hy_s_ball⟩, hgt⟩
  have ht_s_half : t_s ∈ Ioo (T - ρ ^ 2 / 2) T :=
    ⟨by nlinarith [ht_s_r.1, sq_pos_of_pos hρ_pos], ht_s_r.2⟩
  exact absurd (hspeed_bound t_s ht_s_half y_s hy_s_ball) (not_le_of_gt hgt)

/-- Corollary 6.2 (`LocalBound → LocalOrlicz`), discharging `NestedBound` via
`localLog_nested_bound`. -/
theorem localOrlicz_of_localBound
    (hJS : JiaSverak21)
    (hCZ : CalderonZygmundPressure)
    (hHarm : HarmonicInteriorEstimate) :
    LocalBound → LocalOrlicz :=
  localOrlicz_of_localBound_and_nested localLog_nested_bound hJS hCZ hHarm

/-! ## Navier–Stokes pressure Poisson equation and purely harmonic-analytic CZ hypothesis

We also derive `-Δp = ∑_{i,j} ∂_i ∂_j (u_i u_j)` directly from `Solution` (using Schwarz symmetry
of second derivatives and the solenoidal constraint `divV (u t) = 0`), reducing
`CalderonZygmundPressure` to the purely harmonic-analytic double-Riesz transform specification
`CalderonZygmundRiesz` with no reference to `Solution` or Navier–Stokes.
-/

lemma space_eq_sum_direction (v : Space) :
    v = ∑ j : Fin 3, (v j) • direction j := by
  ext m
  fin_cases m <;> simp [Fin.sum_univ_three, direction, EuclideanSpace.single]

lemma dx_congr_eventuallyEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : Space → E} {z : Space} (h : f₁ =ᶠ[𝓝 z] f₂) (k : Fin 3) :
    dx f₁ k z = dx f₂ k z := by
  change fderiv ℝ f₁ z (direction k) = fderiv ℝ f₂ z (direction k)
  rw [h.fderiv_eq]

lemma dx_coord {g : Space → Space} {z : Space} (hg : DifferentiableAt ℝ g z) (k i : Fin 3) :
    dx (fun w => g w i) k z = dx g k z i := by
  let π_i : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp := π_i.hasFDerivAt.comp z hg.hasFDerivAt
  change fderiv ℝ (π_i ∘ g) z (direction k) = _
  rw [hcomp.fderiv]
  rfl

lemma dx_sub_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : Space → E} {z : Space}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z) (k : Fin 3) :
    dx (fun w => f₁ w - f₂ w) k z = dx f₁ k z - dx f₂ k z := by
  change fderiv ℝ (f₁ - f₂) z (direction k) = _
  rw [(hf₁.hasFDerivAt.sub hf₂.hasFDerivAt).fderiv]
  rfl

lemma dx_finset_sum_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
    (s : Finset ι) {f : ι → Space → E} {z : Space}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) z) (k : Fin 3) :
    dx (fun w => ∑ j ∈ s, f j w) k z = ∑ j ∈ s, dx (f j) k z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold dx
    simp
  | insert a s has ih =>
    have ha : DifferentiableAt ℝ (f a) z := hf a (Finset.mem_insert_self a s)
    have hs : DifferentiableAt ℝ (fun w => ∑ j ∈ s, f j w) z := by
      have hsum : ∀ t : Finset ι, (∀ j ∈ t, DifferentiableAt ℝ (f j) z) →
          DifferentiableAt ℝ (fun w => ∑ j ∈ t, f j w) z := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | insert b t hbt iht =>
          simp only [Finset.sum_insert hbt]
          exact (ht b (Finset.mem_insert_self b t)).add
            (iht (fun j hj => ht j (Finset.mem_insert_of_mem hj)))
      exact hsum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert has]
    change fderiv ℝ (f a + fun w => ∑ j ∈ s, f j w) z (direction k) =
      dx (f a) k z + ∑ j ∈ s, dx (f j) k z
    rw [(ha.hasFDerivAt.add hs.hasFDerivAt).fderiv]
    exact congrArg (dx (f a) k z + ·) (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma dx_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} {Ω : Set Space} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (i k : Fin 3) {z : Space} (hz : z ∈ Ω) :
    dx (dx g k) i z = dx (dx g i) k z := by
  have hg_at : ContDiffAt ℝ ∞ g z := hg.contDiffAt (hΩ.mem_nhds hz)
  have hsymm : IsSymmSndFDerivAt ℝ g z := hg_at.isSymmSndFDerivAt (by simp)
  have hfderiv_smooth : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hg).2
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hfderiv_smooth).1 z hz).differentiableAt
      (hΩ.mem_nhds hz)
  let ev_k : (Space →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (direction k)
  let ev_i : (Space →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (direction i)
  have h1 : HasFDerivAt (dx g k) (ev_k.comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    ev_k.hasFDerivAt.comp z hfderiv_diff.hasFDerivAt
  have h2 : HasFDerivAt (dx g i) (ev_i.comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    ev_i.hasFDerivAt.comp z hfderiv_diff.hasFDerivAt
  change fderiv ℝ (dx g k) z (direction i) = fderiv ℝ (dx g i) z (direction k)
  rw [h1.fderiv, h2.fderiv]
  exact hsymm.eq (direction i) (direction k)

lemma dx_deriv_comm {u : Velocity} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hu : smooth u Ω I)
    (i : Fin 3) {t : ℝ} (ht : t ∈ I) {y : Space} (hy : y ∈ Ω) :
    dx (fun z => deriv (fun s => u s z) t) i y = deriv (fun s => dx (u s) i y) t := by
  let U : ℝ × Space → Space := Function.uncurry u
  have hIO_open : IsOpen (I ×ˢ Ω) := hI.prod hΩ
  obtain ⟨hU_diffOn, hfU_smooth⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen hIO_open).mp hu
  have hU_at : ContDiffAt ℝ ∞ U (t, y) := hu.contDiffAt (hIO_open.mem_nhds ⟨ht, hy⟩)
  have hsymm : IsSymmSndFDerivAt ℝ U (t, y) := hU_at.isSymmSndFDerivAt (by simp)
  have hfU_diff : DifferentiableAt ℝ (fderiv ℝ U) (t, y) :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hIO_open).mp hfU_smooth).1 (t, y)
      ⟨ht, hy⟩).differentiableAt (hIO_open.mem_nhds ⟨ht, hy⟩)
  have hU_diff : ∀ s ∈ I, ∀ z ∈ Ω, DifferentiableAt ℝ U (s, z) := fun s hs z hz =>
    (hU_diffOn (s, z) ⟨hs, hz⟩).differentiableAt (hIO_open.mem_nhds ⟨hs, hz⟩)
  have htime_eq : ∀ z ∈ Ω, deriv (fun s => u s z) t = fderiv ℝ U (t, z) (1, 0) := by
    intro z hz
    have h_emb : HasFDerivAt (fun s : ℝ => (s, z))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space)) t :=
      (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) z t)
    have hcomp := (hU_diff t ht z hz).hasFDerivAt.comp t h_emb
    exact hcomp.hasDerivAt.deriv
  have hspace_eq : ∀ s ∈ I, dx (u s) i y = fderiv ℝ U (s, y) (0, direction i) := by
    intro s hs
    have h_emb : HasFDerivAt (fun z : Space => (s, z))
        ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) y :=
      (hasFDerivAt_const (𝕜 := ℝ) s y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    have hcomp := (hU_diff s hs y hy).hasFDerivAt.comp y h_emb
    change fderiv ℝ (U ∘ fun z : Space => (s, z)) y (direction i) = _
    rw [hcomp.fderiv]
    rfl
  let ev_t : (ℝ × Space →L[ℝ] Space) →L[ℝ] Space :=
    ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))
  let ev_x : (ℝ × Space →L[ℝ] Space) →L[ℝ] Space :=
    ContinuousLinearMap.apply ℝ Space ((0 : ℝ), direction i)
  have hev_y : (fun z => deriv (fun s => u s z) t) =ᶠ[𝓝 y]
      fun z => ev_t (fderiv ℝ U (t, z)) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    exact htime_eq z hz
  have hev_t : (fun s => dx (u s) i y) =ᶠ[𝓝 t]
      fun s => ev_x (fderiv ℝ U (s, y)) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hspace_eq s hs
  have hemb_y : HasFDerivAt (fun z : Space => (t, z))
      ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) y :=
    (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  have hemb_t : HasFDerivAt (fun s : ℝ => (s, y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space)) t :=
    (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) y t)
  have hlhs := ev_t.hasFDerivAt.comp y (hfU_diff.hasFDerivAt.comp y hemb_y)
  have hrhs := ev_x.hasFDerivAt.comp t (hfU_diff.hasFDerivAt.comp t hemb_t)
  rw [dx_congr_eventuallyEq hev_y i, hev_t.deriv_eq]
  change fderiv ℝ (ev_t ∘ (fderiv ℝ U ∘ fun z : Space => (t, z))) y (direction i) =
    deriv (ev_x ∘ (fderiv ℝ U ∘ fun s : ℝ => (s, y))) t
  rw [hlhs.fderiv, hrhs.hasDerivAt.deriv]
  exact hsymm.eq (0, direction i) (1, 0)

/-- Classical pressure Poisson equation `-Δp = ∑_{i,j} ∂_i ∂_j (u_i u_j)` derived directly from
`Solution` (incompressible Navier–Stokes momentum and solenoidal equations). -/
theorem solution_pressure_poisson {u : Velocity} {p : Pressure} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hSol : Solution u p Ω I) :
    ∀ t ∈ I, ∀ y ∈ Ω,
      lap (p t) y = - ∑ i : Fin 3, ∑ j : Fin 3, dx (dx (fun z => u t z i * u t z j) j) i y := by
  intro t ht y hy
  have hIO_open : IsOpen (I ×ˢ Ω) := hI.prod hΩ
  have hu_t_smooth : ContDiffOn ℝ ∞ (u t) Ω :=
    hSol.velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨ht, hz⟩)
  obtain ⟨hu_t_diffOn, hf_u_smooth⟩ :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hu_t_smooth
  have hu_diff : ∀ z ∈ Ω, DifferentiableAt ℝ (u t) z := fun z hz =>
    (hu_t_diffOn z hz).differentiableAt (hΩ.mem_nhds hz)
  have hdx_u_smooth : ∀ k : Fin 3, ContDiffOn ℝ ∞ (dx (u t) k) Ω := fun k => by
    unfold dx
    exact ((ContinuousLinearMap.apply ℝ Space (direction k)).contDiff.contDiffOn).comp
      hf_u_smooth (mapsTo_univ _ _)
  have hdx2_u_smooth : ∀ k m : Fin 3, ContDiffOn ℝ ∞ (dx (dx (u t) k) m) Ω := fun k m => by
    have hfk := ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp (hdx_u_smooth k)).2
    unfold dx
    exact ((ContinuousLinearMap.apply ℝ Space (direction m)).contDiff.contDiffOn).comp
      hfk (mapsTo_univ _ _)
  have hcoord_smooth : ∀ {g : Space → Space}, ContDiffOn ℝ ∞ g Ω → ∀ i : Fin 3,
      ContDiffOn ℝ ∞ (fun z => g z i) Ω := fun {g} hg i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn).comp hg (mapsTo_univ _ _)
  have hsmooth_diffAt : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : Space → E}, ContDiffOn ℝ ∞ g Ω → ∀ z ∈ Ω, DifferentiableAt ℝ g z :=
    fun {_} [_] [_] {_} hg z hz =>
      (((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hg).1 z hz).differentiableAt (hΩ.mem_nhds hz)
  -- (1) Convection divergence: `(fderiv ℝ (u t) z (u t z)) i = ∑ j, dx (u_i * u_j) j z` on `Ω`
  have hconv_eq : ∀ i : Fin 3, ∀ z ∈ Ω,
      (fderiv ℝ (u t) z (u t z)) i =
        ∑ j : Fin 3, dx (fun w => u t w i * u t w j) j z := by
    intro i z hz
    have hprod_j : ∀ j : Fin 3,
        dx (fun w => u t w i * u t w j) j z =
          (dx (u t) j z i) * (u t z j) + (u t z i) * (dx (u t) j z j) := by
      intro j
      have hdi : DifferentiableAt ℝ (fun w => u t w i) z :=
        hsmooth_diffAt (hcoord_smooth hu_t_smooth i) z hz
      have hdj : DifferentiableAt ℝ (fun w => u t w j) z :=
        hsmooth_diffAt (hcoord_smooth hu_t_smooth j) z hz
      change fderiv ℝ ((fun w => u t w i) * (fun w => u t w j)) z (direction j) = _
      rw [(hdi.hasFDerivAt.mul hdj.hasFDerivAt).fderiv]
      change u t z i * dx (fun w => u t w j) j z + u t z j * dx (fun w => u t w i) j z = _
      rw [dx_coord (hu_diff z hz) j i, dx_coord (hu_diff z hz) j j]
      ring
    simp_rw [hprod_j]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsol : (∑ j : Fin 3, dx (u t) j z j) = 0 := hSol.solenoidal t ht z hz
    rw [hsol, mul_zero, add_zero]
    conv_lhs => rw [space_eq_sum_direction (u t z)]
    rw [map_sum]
    simp only [Fin.sum_univ_three, map_smul]
    change (u t z 0 • dx (u t) 0 z + u t z 1 • dx (u t) 1 z + u t z 2 • dx (u t) 2 z) i = _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hprod_dx_smooth : ∀ i j : Fin 3,
      ContDiffOn ℝ ∞ (dx (fun w => u t w i * u t w j) j) Ω := by
    intro i j
    have hprod_sm : ContDiffOn ℝ ∞ (fun w => u t w i * u t w j) Ω :=
      (hcoord_smooth hu_t_smooth i).mul (hcoord_smooth hu_t_smooth j)
    have hfprod := ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hprod_sm).2
    unfold dx
    exact ((ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff.contDiffOn).comp
      hfprod (mapsTo_univ _ _)
  -- (2) Time-derivative divergence vanishes: `∑ i, dx (fun z => (deriv (u · z) t) i) i y = 0`
  let A_vec : Space → Space := fun z => deriv (fun s => u s z) t
  have hA_smooth : ContDiffOn ℝ ∞ A_vec Ω := by
    let U : ℝ × Space → Space := Function.uncurry u
    have hfU_smooth := ((contDiffOn_infty_iff_fderiv_of_isOpen hIO_open).mp hSol.velocity).2
    let ev_t : (ℝ × Space →L[ℝ] Space) →L[ℝ] Space :=
      ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))
    have hA_eq : EqOn A_vec (fun z => ev_t (fderiv ℝ U (t, z))) Ω := by
      intro z hz
      have hU_d : DifferentiableAt ℝ U (t, z) :=
        (((contDiffOn_infty_iff_fderiv_of_isOpen hIO_open).mp hSol.velocity).1 (t, z)
          ⟨ht, hz⟩).differentiableAt (hIO_open.mem_nhds ⟨ht, hz⟩)
      have h_emb : HasFDerivAt (fun s : ℝ => (s, z))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space)) t :=
        (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) z t)
      exact (hU_d.hasFDerivAt.comp t h_emb).hasDerivAt.deriv
    have h_rhs_sm : ContDiffOn ℝ ∞ (fun z => ev_t (fderiv ℝ U (t, z))) Ω :=
      ev_t.contDiff.contDiffOn.comp
        (hfU_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩))
        (mapsTo_univ _ _)
    exact h_rhs_sm.congr hA_eq
  have hdiv_A : (∑ i : Fin 3, dx (fun z => A_vec z i) i y) = 0 := by
    have h_each : ∀ i : Fin 3,
        dx (fun z => A_vec z i) i y = deriv (fun s => dx (u s) i y i) t := by
      intro i
      rw [dx_coord (hsmooth_diffAt hA_smooth y hy) i i,
        dx_deriv_comm hΩ hI hSol.velocity i ht hy]
      -- Pull `i`-th coordinate inside `deriv`
      let π_i : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      have h_s_diff : DifferentiableAt ℝ (fun s => dx (u s) i y) t := by
        let U : ℝ × Space → Space := Function.uncurry u
        have hfU_smooth := ((contDiffOn_infty_iff_fderiv_of_isOpen hIO_open).mp hSol.velocity).2
        let ev_x : (ℝ × Space →L[ℝ] Space) →L[ℝ] Space :=
          ContinuousLinearMap.apply ℝ Space ((0 : ℝ), direction i)
        have hev_s : (fun s => dx (u s) i y) =ᶠ[𝓝 t] fun s => ev_x (fderiv ℝ U (s, y)) := by
          filter_upwards [hI.mem_nhds ht] with s hs
          have hU_d : DifferentiableAt ℝ U (s, y) :=
            (((contDiffOn_infty_iff_fderiv_of_isOpen hIO_open).mp hSol.velocity).1 (s, y)
              ⟨hs, hy⟩).differentiableAt (hIO_open.mem_nhds ⟨hs, hy⟩)
          have h_emb : HasFDerivAt (fun z : Space => (s, z))
              ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) y :=
            (hasFDerivAt_const (𝕜 := ℝ) s y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
          have hcomp := (hU_d.hasFDerivAt.comp y h_emb).fderiv
          change fderiv ℝ (U ∘ fun z : Space => (s, z)) y (direction i) = _
          rw [hcomp]
          rfl
        have hsm_s : ContDiffOn ℝ ∞ (fun s => ev_x (fderiv ℝ U (s, y))) I :=
          ev_x.contDiff.contDiffOn.comp
            (hfU_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
              (fun s hs => ⟨hs, hy⟩)) (mapsTo_univ _ _)
        have hd_s : DifferentiableAt ℝ (fun s => ev_x (fderiv ℝ U (s, y))) t :=
          (((contDiffOn_infty_iff_fderiv_of_isOpen hI).mp hsm_s).1 t ht).differentiableAt
            (hI.mem_nhds ht)
        exact hd_s.congr_of_eventuallyEq hev_s
      exact ((π_i.hasFDerivAt.comp_hasDerivAt t h_s_diff.hasDerivAt).deriv).symm
    simp_rw [h_each]
    -- Sum `deriv` over `Fin 3`
    have h_s_coord_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun s => dx (u s) i y i) t := by
      intro i
      let U : ℝ × Space → Space := Function.uncurry u
      have hfU_smooth := ((contDiffOn_infty_iff_fderiv_of_isOpen hIO_open).mp hSol.velocity).2
      let ev_x : (ℝ × Space →L[ℝ] Space) →L[ℝ] Space :=
        ContinuousLinearMap.apply ℝ Space ((0 : ℝ), direction i)
      let π_i : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      have hev_s : (fun s => dx (u s) i y i) =ᶠ[𝓝 t]
          fun s => π_i (ev_x (fderiv ℝ U (s, y))) := by
        filter_upwards [hI.mem_nhds ht] with s hs
        have hU_d : DifferentiableAt ℝ U (s, y) :=
          (((contDiffOn_infty_iff_fderiv_of_isOpen hIO_open).mp hSol.velocity).1 (s, y)
            ⟨hs, hy⟩).differentiableAt (hIO_open.mem_nhds ⟨hs, hy⟩)
        have h_emb : HasFDerivAt (fun z : Space => (s, z))
            ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) y :=
          (hasFDerivAt_const (𝕜 := ℝ) s y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
        have hcomp := (hU_d.hasFDerivAt.comp y h_emb).fderiv
        change (fderiv ℝ (U ∘ fun z : Space => (s, z)) y (direction i)) i = _
        rw [hcomp]
        rfl
      have hsm_s : ContDiffOn ℝ ∞ (fun s => π_i (ev_x (fderiv ℝ U (s, y)))) I :=
        (π_i.comp ev_x).contDiff.contDiffOn.comp
          (hfU_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
            (fun s hs => ⟨hs, hy⟩)) (mapsTo_univ _ _)
      have hd_s : DifferentiableAt ℝ (fun s => π_i (ev_x (fderiv ℝ U (s, y)))) t :=
        (((contDiffOn_infty_iff_fderiv_of_isOpen hI).mp hsm_s).1 t ht).differentiableAt
          (hI.mem_nhds ht)
      exact hd_s.congr_of_eventuallyEq hev_s
    have hsum_deriv : (∑ i : Fin 3, deriv (fun s => dx (u s) i y i) t) =
        deriv (fun s => ∑ i : Fin 3, dx (u s) i y i) t := by
      simp only [Fin.sum_univ_three]
      have h01 := (h_s_coord_diff 0).hasDerivAt.add (h_s_coord_diff 1).hasDerivAt
      have h012 := (h01.add (h_s_coord_diff 2).hasDerivAt).deriv
      exact h012.symm
    rw [hsum_deriv]
    have hev_div0 : (fun s => ∑ i : Fin 3, dx (u s) i y i) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact hSol.solenoidal s hs y hy
    rw [hev_div0.deriv_eq, deriv_const]
  -- (3) Laplacian divergence vanishes: `∑ i, dx (fun z => (lap (u t) z) i) i y = 0`
  let L_vec : Space → Space := lap (u t)
  have hL_coord_eq : ∀ i : Fin 3, ∀ z ∈ Ω,
      L_vec z i = ∑ k : Fin 3, dx (dx (u t) k) k z i := by
    intro i z _
    dsimp [L_vec, lap]
    simp [Fin.sum_univ_three]
  have hL_coord_smooth : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun z => L_vec z i) Ω := by
    intro i
    have hsum_sm : ContDiffOn ℝ ∞ (fun z => ∑ k : Fin 3, dx (dx (u t) k) k z i) Ω := by
      simp only [Fin.sum_univ_three]
      exact ((hcoord_smooth (hdx2_u_smooth 0 0) i).add
        (hcoord_smooth (hdx2_u_smooth 1 1) i)).add (hcoord_smooth (hdx2_u_smooth 2 2) i)
    exact hsum_sm.congr (hL_coord_eq i)
  have hdiv_L : (∑ i : Fin 3, dx (fun z => L_vec z i) i y) = 0 := by
    have h_each : ∀ i : Fin 3,
        dx (fun z => L_vec z i) i y =
          ∑ k : Fin 3, dx (fun z => dx (dx (u t) i) k z i) k y := by
      intro i
      have hev_L : (fun z => L_vec z i) =ᶠ[𝓝 y]
          fun z => ∑ k : Fin 3, dx (dx (u t) k) k z i := by
        filter_upwards [hΩ.mem_nhds hy] with z hz
        exact hL_coord_eq i z hz
      have h1 : dx (fun z => L_vec z i) i y =
          dx (fun z => ∑ k : Fin 3, dx (dx (u t) k) k z i) i y :=
        dx_congr_eventuallyEq hev_L i
      rw [h1, dx_finset_sum_apply Finset.univ
        (fun k _ => hsmooth_diffAt (hcoord_smooth (hdx2_u_smooth k k) i) y hy) i]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [dx_coord (hsmooth_diffAt (hdx2_u_smooth k k) y hy) i i]
      -- Swap outer `k, i` via `dx_comm` on `g = dx (u t) k`, then inner `k, i` on `g = u t`
      rw [dx_comm hΩ (hdx_u_smooth k) i k hy]
      have hev_ki : dx (dx (u t) k) i =ᶠ[𝓝 y] dx (dx (u t) i) k := by
        filter_upwards [hΩ.mem_nhds hy] with z hz
        exact dx_comm hΩ hu_t_smooth i k hz
      have h2 : dx (dx (dx (u t) k) i) k y = dx (dx (dx (u t) i) k) k y :=
        dx_congr_eventuallyEq hev_ki k
      rw [h2, ← dx_coord (hsmooth_diffAt (hdx2_u_smooth i k) y hy) k i]
    simp_rw [h_each]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [← dx_finset_sum_apply Finset.univ
      (fun i _ => hsmooth_diffAt (hcoord_smooth (hdx2_u_smooth i k) i) y hy) k]
    have hev_zero : (fun z => ∑ i : Fin 3, dx (dx (u t) i) k z i) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      have h3 : (∑ i : Fin 3, dx (dx (u t) i) k z i) =
          dx (fun w => ∑ i : Fin 3, dx (u t) i w i) k z := by
        rw [dx_finset_sum_apply Finset.univ
          (fun i _ => hsmooth_diffAt (hcoord_smooth (hdx_u_smooth i) i) z hz) k]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (dx_coord (hsmooth_diffAt (hdx_u_smooth i) z hz) k i).symm
      rw [h3]
      have hev_sol : (fun w => ∑ i : Fin 3, dx (u t) i w i) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        exact hSol.solenoidal t ht w hw
      rw [dx_congr_eventuallyEq hev_sol k]
      unfold dx
      simp
    rw [dx_congr_eventuallyEq hev_zero k]
    unfold dx
    simp
  -- (4) Combine momentum identity `dx (p t) i z = L_vec z i - A_vec z i - B_vec z i` on `Ω`
  let B_coord : Fin 3 → Space → ℝ := fun i z => ∑ j : Fin 3, dx (fun w => u t w i * u t w j) j z
  have hB_smooth : ∀ i : Fin 3, ContDiffOn ℝ ∞ (B_coord i) Ω := by
    intro i
    dsimp [B_coord]
    simp only [Fin.sum_univ_three]
    exact ((hprod_dx_smooth i 0).add (hprod_dx_smooth i 1)).add (hprod_dx_smooth i 2)
  have hdx_p_eq : ∀ i : Fin 3,
      dx (dx (p t) i) i y =
        dx (fun z => L_vec z i) i y - dx (fun z => A_vec z i) i y - dx (B_coord i) i y := by
    intro i
    have hev_p : dx (p t) i =ᶠ[𝓝 y] fun z => L_vec z i - A_vec z i - B_coord i z := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      have hmom := hSol.momentum t (by rwa [hI.interior_eq]) z hz
      have hmom_i : (deriv (fun s => u s z) t + fderiv ℝ (u t) z (u t z)) i =
          (lap (u t) z - grad (p t) z) i := congrArg (fun v : Space => v i) hmom
      have hgrad_i : (grad (p t) z) i = dx (p t) i z := rfl
      simp only [PiLp.add_apply, PiLp.sub_apply] at hmom_i
      rw [hgrad_i, hconv_eq i z hz] at hmom_i
      dsimp [L_vec, A_vec, B_coord]
      linarith
    have hL_d := hsmooth_diffAt (hL_coord_smooth i) y hy
    have hA_d := hsmooth_diffAt (hcoord_smooth hA_smooth i) y hy
    have hLA_d : DifferentiableAt ℝ (fun z => L_vec z i - A_vec z i) y := hL_d.sub hA_d
    have hB_d := hsmooth_diffAt (hB_smooth i) y hy
    have heq1 : dx (dx (p t) i) i y = dx (fun z => L_vec z i - A_vec z i - B_coord i z) i y :=
      dx_congr_eventuallyEq hev_p i
    rw [heq1, dx_sub_apply hLA_d hB_d i, dx_sub_apply hL_d hA_d i]
  unfold lap
  simp_rw [hdx_p_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hdiv_L, hdiv_A, sub_zero, zero_sub]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact dx_finset_sum_apply Finset.univ
    (fun j _ => hsmooth_diffAt (hprod_dx_smooth i j) y hy) i

/-- Combining `CalderonZygmundRiesz` with the Navier–Stokes pressure Poisson equation
`solution_pressure_poisson` yields `CalderonZygmundPressure`. -/
theorem calderonZygmundPressure_of_riesz (hRiesz : CalderonZygmundRiesz) :
    CalderonZygmundPressure := by
  rcases hRiesz with ⟨RieszP, C_cz, C_ker, hC_cz, hC_ker, hInt, hExt, hCZ, hKer, hLapR⟩
  refine ⟨RieszP, C_cz, C_ker, hC_cz, hC_ker, hInt, hExt, hCZ, hKer, ?_⟩
  intro u p Ω I hΩ hI hSol x₀ R hR hcb t ht y hy
  have hB_sub : ball x₀ R ⊆ Ω := Subset.trans ball_subset_closedBall hcb
  have hu_ball : ContDiffOn ℝ ∞ (u t) (ball x₀ R) :=
    hSol.velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨ht, hB_sub hz⟩)
  have hp_ball : ContDiffOn ℝ ∞ (p t) (ball x₀ R) :=
    hSol.pressure.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨ht, hB_sub hz⟩)
  have hR_ball : ContDiffOn ℝ ∞ (RieszP (u t) (ball x₀ R)) (ball x₀ R) :=
    (hInt u Ω I hΩ hI hSol.velocity x₀ R hR hcb).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩)
  have hdiffAt : ∀ {g : Space → ℝ}, ContDiffOn ℝ ∞ g (ball x₀ R) →
      ∀ z ∈ ball x₀ R, DifferentiableAt ℝ g z := fun {g} hg z hz =>
    (((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mp hg).1 z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)
  have hdx_smooth : ∀ {g : Space → ℝ}, ContDiffOn ℝ ∞ g (ball x₀ R) → ∀ i : Fin 3,
      ContDiffOn ℝ ∞ (dx g i) (ball x₀ R) := fun {g} hg i => by
    have hfg := ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mp hg).2
    unfold dx
    exact ((ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.contDiffOn).comp
      hfg (mapsTo_univ _ _)
  have hlap_sub : lap (fun z => p t z - RieszP (u t) (ball x₀ R) z) y =
      lap (p t) y - lap (RieszP (u t) (ball x₀ R)) y := by
    unfold lap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hev : dx (fun z => p t z - RieszP (u t) (ball x₀ R) z) i =ᶠ[𝓝 y]
        fun z => dx (p t) i z - dx (RieszP (u t) (ball x₀ R)) i z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact dx_sub_apply (hdiffAt hp_ball z hz) (hdiffAt hR_ball z hz) i
    have h1 : dx (dx (fun z => p t z - RieszP (u t) (ball x₀ R) z) i) i y =
        dx (fun z => dx (p t) i z - dx (RieszP (u t) (ball x₀ R)) i z) i y :=
      dx_congr_eventuallyEq hev i
    rw [h1, dx_sub_apply (hdiffAt (hdx_smooth hp_ball i) y hy)
      (hdiffAt (hdx_smooth hR_ball i) y hy) i]
  have hclosed : ContinuousOn (u t) (closedBall x₀ R) :=
    hSol.velocity.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hz => ⟨ht,hcb hz⟩)
  rw [hlap_sub, solution_pressure_poisson hΩ hI hSol t ht y (hB_sub hy),
    hLapR (u t) x₀ R hR hclosed hu_ball y hy, sub_self]

/-- Corollary 6.2 (`LocalBound → LocalOrlicz`) from `NestedBound`, `JiaSverak21`, the purely
harmonic-analytic double-Riesz transform specification `CalderonZygmundRiesz`, and
`HarmonicInteriorEstimate`. -/
theorem localOrlicz_of_localBound_riesz_and_nested
    (hNested : NestedBound)
    (hJS : JiaSverak21)
    (hRiesz : CalderonZygmundRiesz)
    (hHarm : HarmonicInteriorEstimate) :
    LocalBound → LocalOrlicz :=
  localOrlicz_of_localBound_and_nested hNested hJS
    (calderonZygmundPressure_of_riesz hRiesz) hHarm

/-- Corollary 6.2 (`LocalBound → LocalOrlicz`) from `JiaSverak21`, the purely harmonic-analytic
double-Riesz transform specification `CalderonZygmundRiesz`, and `HarmonicInteriorEstimate`,
with `NestedBound` proved internally via `localLog_nested_bound`. -/
theorem localOrlicz_of_localBound_riesz
    (hJS : JiaSverak21)
    (hRiesz : CalderonZygmundRiesz)
    (hHarm : HarmonicInteriorEstimate) :
    LocalBound → LocalOrlicz :=
  localOrlicz_of_localBound_riesz_and_nested localLog_nested_bound hJS hRiesz hHarm

end CriticalFlow.OrliczLocal
