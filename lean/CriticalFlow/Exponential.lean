-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Definitions

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- A polynomial cost is paid for by an arbitrarily small linear
exponential at large arguments. -/
theorem polynomial_le_exp (M : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, M*x^n ≤ exp (b*x) := by
  have h := (tendsto_const_nhds (x := M)).mul
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) b hb)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx
  change M * (x^(n:ℝ) * exp (-b*x)) < 1 at hx
  rw [rpow_natCast,neg_mul,exp_neg,← mul_assoc,← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _),one_mul] at hx
  exact hx.le

/-- The power factor paid at the initial Gaussian is less than the
quadratic exponential available from the unit-radius tail. -/
theorem gaussian_multiplier (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 →
      t^(3/2 : ℝ) * (exp 1 * t * N^2)^(10000*C*N) ≤ exp (N^2/8) := by
  have hc' : 0 < C := by linarith
  have hlog := isLittleO_log_id_atTop.bound
    (show 0 < (1/(320000*C) : ℝ) by positivity)
  filter_upwards [eventually_ge_atTop (160000*C),hlog] with N hN hlog'
  intro t ht ht'
  have hn : 1 < N := by linarith
  have hn' : 0 < N := by linarith
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos hn',abs_of_nonneg (log_nonneg hn.le)] at hlog'
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hlog'
  have hmul : (1+2*log N)*(10000*C) ≤ N/8 := by linarith
  calc
    _ ≤ (exp 1 * t * N^2)^(10000*C*N) :=
      mul_le_of_le_one_left (by positivity)
        (rpow_le_one ht.le ht' (by norm_num))
    _ ≤ (exp 1 * 1 * N^2)^(10000*C*N) := by gcongr
    _ ≤ _ := by
      rw [mul_one,rpow_def_of_pos (by positivity),exp_le_exp,log_mul (exp_pos _).ne'
        (by positivity),log_exp,log_pow]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hmul hn'.le]

/-- Normalized algebra of the second Carleman estimate. The constants
C and B are fixed before choosing the time scale. -/
theorem gaussian_division {C B : ℝ} (hc : 1 ≤ C) (hb : 0 ≤ B) :
    ∃ N₀ : ℝ, 64 ≤ N₀ ∧ ∀ N t E X Y L : ℝ, N₀ ≤ N → 0 < t → t ≤ 1 →
    0 ≤ Y → X ≤ B*N^5 → Y ≤ N^3*(E + B*N^5*exp (-N^2/4)) →
    exp (-2*N) ≤ L →
    L ≤ C * (exp (-20*N) * X +
      t^(3/2 : ℝ) * (exp 1*t*N^2)^(10000*C*N) * Y) →
    exp (-N^2/4) ≤ E := by
  have hlarge := (eventually_ge_atTop (64:ℝ)).and ((gaussian_multiplier C hc).and
    (polynomial_le_exp (C*(1+B)) 8 (b := 1) one_pos))
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 hlarge
  refine ⟨N₀,(hN N₀ le_rfl).1,?_⟩
  intro N t E X Y L hn ht ht' hy hx hy' hl hu
  by_contra! he
  obtain ⟨h₀,h₁,h₂⟩ := hN N hn
  have hn' : 1 ≤ N := by linarith
  have hc' : 0 < C := by linarith
  rw [one_mul] at h₂
  have h₃ : C*(B*N^5) ≤ exp N := by
    rw [← mul_assoc]
    apply le_trans _ h₂
    gcongr
    · linarith
    · norm_num
  have h₄ : C * (exp (-20*N)*X) ≤ exp (-3*N) := by
    calc
      _ ≤ exp (-20*N) * exp N := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hx hc'.le).trans h₃)
          (exp_pos _).le
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
  have h₅ : C * Y ≤ exp N * exp (-N^2/4) := by
    have h₆ : 1+B*N^5 ≤ (1+B)*N^5 := by
      linarith [one_le_pow₀ hn' (n := 5)]
    calc
      _ ≤ C * (N^3*((1+B*N^5)*exp (-N^2/4))) := by
        apply mul_le_mul_of_nonneg_left _ hc'.le
        apply hy'.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ ≤ C * (N^3*(((1+B)*N^5)*exp (-N^2/4))) := by gcongr
      _ = C*(1+B)*N^8 * exp (-N^2/4) := by ring
      _ ≤ _ := by gcongr
  have h₇ : C * (t^(3/2 : ℝ) * (exp 1*t*N^2)^(10000*C*N) * Y) ≤ exp (-3*N) := by
    rw [mul_left_comm]
    apply (mul_le_mul (h₁ t ht ht') h₅ (by positivity) (exp_pos _).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    nlinarith
  have h₈ : exp (-3*N) + exp (-3*N) < exp (-2*N) := by
    rw [← two_mul, show -2*N = N + -3*N by ring, exp_add]
    exact mul_lt_mul_of_pos_right (by linarith [add_one_le_exp N]) (exp_pos _)
  linarith only [hl,hu,h₄,h₇,h₈]

end CriticalFlow
