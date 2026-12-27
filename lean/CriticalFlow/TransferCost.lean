-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.GaussianLower

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Gaussian

def Test (v : Velocity) (P D T : ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry v) ∧
  (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0:Space) (100*D),
    ‖backward v t x‖ ≤ P*(‖v t x‖ + √(gradSq (v t) x)) ∧
    ‖v t x‖ + √(gradSq (v t) x) ≤ 10*P) ∧
  (∀ t ∈ Icc (T/20000) (2*(T/20000)), P⁻¹ ≤ energy (v t) (ball 0 D))

private theorem diff_bound {P T C₀ : ℝ} (hp : 1 ≤ P) (ht : 0 < T) (hc : 1 ≤ C₀)
    (hc' : C₀*T*P^2 ≤ 1) :
    P ≤ (C₀*T)⁻¹ ∧ P ≤ (√(C₀*T))⁻¹ := by
  have hp' : 0 < P := by linarith
  have hc₀ : 0 < C₀*T := mul_pos (by linarith) ht
  constructor
  · rw [← one_div,le_div_iff₀ hc₀]
    exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left
      (le_self_pow₀ hp (by norm_num : 2 ≠ (0:ℕ))) hc₀.le).trans hc')
  rw [← one_div,le_div_iff₀ (sqrt_pos.2 hc₀)]
  have h : (P*√(C₀*T))^2 ≤ 1 := by rw [mul_pow, sq_sqrt hc₀.le,mul_comm]; exact hc'
  nlinarith

theorem transfer_cost (tao : Tao43) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ P D : ℝ, 4 ≤ P → P ≤ D →
      let T := c / P^2
      ∀ v : Velocity, Test v P D T →
      exp (-((D^2/(T/20000))^2)/4) ≤ energy (v 0) (ball 0 1) := by
  obtain ⟨C₀,C,h₀,hC,H⟩ := tao
  obtain ⟨N₀,hN₀,hdiv⟩ := gaussian_division hC B_nonneg
  obtain ⟨M,hM⟩ := eventually_atTop.1 (polynomial_le_exp 20000 1 (b := 1) one_pos)
  let R := max (max N₀ M) C₀
  have hr : N₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr' : M ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr'' : C₀ ≤ R := le_max_right _ _
  have hR : 1 ≤ R := by linarith
  have hR' : 0 < R := by linarith
  let c := R⁻¹
  have hc : 0 < c := inv_pos.mpr hR'
  have hc' : c ≤ 1 := inv_le_one_of_one_le₀ hR
  refine ⟨c,hc,hc',?_⟩
  intro P D hp hd
  let T := c / P^2
  let t₀ := T/20000
  let N := D^2/t₀
  have hp' : 0 < P := by linarith
  have hd' : 0 < D := by linarith
  have ht : 0 < T := by unfold T; positivity
  have ht' : T ≤ 1 := (div_le_self hc.le (by nlinarith : 1 ≤ P^2)).trans hc'
  have ht₀ : 0 < t₀ := by unfold t₀; positivity
  have ht₀' : t₀ ≤ 1 := by unfold t₀; linarith
  have hD : D ≤ N := by
    apply le_trans (by nlinarith : D ≤ D^2)
    rw [show N = D^2/t₀ from rfl,le_div_iff₀ ht₀]
    exact mul_le_of_le_one_right (sq_nonneg _) ht₀'
  have hN : R ≤ N := by
    have hrT : R*T ≤ 1 := by
      unfold T c
      field_simp
      nlinarith
    rw [show N = D^2/t₀ from rfl,le_div_iff₀ ht₀]
    unfold t₀
    nlinarith
  have hNP := hd.trans hD
  have hn : 0 < N := hp'.trans_le hNP
  have hn' : 1 ≤ N := hR.trans hN
  have he : 20000 * P ≤ exp N := by
    have h := hM N (hr'.trans hN)
    rw [pow_one,one_mul] at h
    linarith
  have hT : C₀*T*P^2 ≤ 1 := by
    rw [mul_assoc,show T*P^2 = c by unfold T; field_simp]
    rw [show c = R⁻¹ from rfl,← div_eq_mul_inv,div_le_one hR']
    exact hr''
  have ht₁ : (N^2)⁻¹ ≤ t₀ := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    have hEq : t₀ * N = D^2 := by unfold N; field_simp
    calc
      _ ≤ D^2 := by nlinarith
      _ = t₀*N := hEq.symm
      _ ≤ t₀*N^2 := by gcongr; nlinarith
  dsimp only
  intro v hv
  obtain ⟨hv,hsize,hvort⟩ := hv
  have hsize' : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : Space) (100*D),
      ‖v t x‖ + √(gradSq (v t) x) ≤ 10*N :=
    fun t h x hx => (hsize t h x hx).2.trans (by linarith)
  obtain ⟨h₁,h₂⟩ := diff_bound (by linarith : 1 ≤ P) ht h₀ hT
  have hboot := H T (100*D) ht (by positivity) (by nlinarith) v hv (by
    intro t ht x hx
    apply (hsize t ht x hx).1.trans
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _))) _ (by positivity) ht₁
  have hx := bulk_upper hv hd' hD ht ht' hsize'
  have hy := terminal_upper hv hd' hD (by
    intro x hx
    linarith [hsize' 0 ⟨le_rfl,ht.le⟩ x hx,sqrt_nonneg (gradSq (v 0) x)])
  have hl := observed_lower hv ht₀ (by unfold t₀; ring : T = 20000*t₀) hd' hp'
    (show N = D^2/t₀ from rfl) he hvort
  apply hdiv N t₀ _ _ _ _ (hr.trans hN) ht₀ ht₀'
    (integral_nonneg (fun x => by positivity)) hx hy hl
  change gaussianObserved v T (100*D) t₀ ≤ C *
    (exp (-(100*D)^2/(500*t₀))*gaussianBulk v T (100*D) +
     t₀^(3/2 : ℝ)*(exp 1*t₀/(N^2)⁻¹)^(C*(100*D)^2/t₀)*gaussianEnd v (100*D) (N^2)⁻¹) at hboot
  rwa [show -(100*D)^2/(500*t₀) = -20*N by unfold N; ring,
    show C*(100*D)^2/t₀ = 10000*C*N by unfold N; ring,div_inv_eq_mul] at hboot

end Gaussian
end CriticalFlow
