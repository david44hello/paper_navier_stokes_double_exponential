-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Selection

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

def sourceLength (N : ℝ) := (N^100)⁻¹
def sourceCost (N : ℝ) := 4*N^151

lemma power_grows {N : ℝ} (hn : 2 ≤ N) {i j : ℕ} (h : i ≤ j) :
    N^i ≤ N^j := pow_le_pow_right₀ (by linarith) h

lemma grow {N : ℝ} (hn : 2 ≤ N) {i : ℕ} (h : 1 ≤ i) : N ≤ N^i := by
  simpa using power_grows hn h

theorem source_scale {N c C P : ℝ} (hn : 2 ≤ N)
    (hc : 0 < c) (hc' : c⁻¹ ≤ N) (_hC : 0 < C) (hC' : C ≤ N) (hp : sourceCost N ≤ P) :
    let d := sourceLength N
    0 < d ∧ d+d ≤ (N^20)⁻¹ ∧ d ≤ c*(N^10)^(-4:ℝ) ∧
    (∀ h ∈ Icc 0 d, C*(N^10)^2*h^(1/4:ℝ) ≤ N⁻¹/2) ∧
    3*C*d^(-(3/2):ℝ) ≤ P ∧ P⁻¹ ≤ d/2 ∧ N^4 ≤ P ∧ N^6 ≤ P := by
  intro d
  have hn' : 0 < N := by linarith
  unfold sourceCost at hp
  have hp' : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hd : 0 < d := by unfold d sourceLength; positivity
  have h₂ : 2 ≤ N^80 := hn.trans (grow hn (by decide))
  have hd₂ : d + d ≤ (N^20)⁻¹ := by
    unfold d sourceLength
    field_simp
    linarith
  have hsm : d ≤ c*(N^10)^(-4:ℝ) := by
    have hcn : 1 ≤ N*c := (inv_le_iff_one_le_mul₀ hc).mp hc'
    unfold d sourceLength
    rw [rpow_neg (by positivity : 0 ≤ N^10),show (N^10)^(4:ℝ) = N^40 by norm_num; ring]
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
    rw [div_mul_eq_mul_div,mul_comm c,one_le_div (by positivity)]
    calc
      _ ≤ N^40 * (N*c) := le_mul_of_one_le_right (by positivity) hcn
      _ = N^41 * c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (power_grows hn (by decide)) hc.le
  have hpN : N^151 ≤ P := by linarith [show 0 < N^151 by positivity]
  refine ⟨hd,hd₂,hsm,?_,?_,?_,(power_grows hn (by decide)).trans hpN,
    (power_grows hn (by decide)).trans hpN⟩
  · intro h hh
    have he : d^(1/4:ℝ) = (N^25)⁻¹ := by
      unfold d sourceLength
      rw [inv_rpow (by positivity),← rpow_natCast N 100,← rpow_mul hn'.le]
      norm_num
    have hv := (rpow_le_rpow hh.1 hh.2 (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq he
    calc
      _ ≤ N*(N^10)^2*(N^25)⁻¹ := by have := hh.1; gcongr
      _ ≤ _ := by
        have h₃ : 2 ≤ N^3 := hn.trans (grow hn (by decide))
        field_simp
        linarith
  · have he : d^(-(3/2):ℝ) = N^150 := by
      unfold d sourceLength
      rw [rpow_neg (by positivity),inv_rpow (by positivity), inv_inv,
        ← rpow_natCast N 100,← rpow_mul hn'.le]
      norm_num
    rw [he]
    calc
      _ ≤ 3*N*N^150 := by gcongr
      _ = 3*N^151 := by ring
      _ ≤ _ := by linarith [show 0 < N^151 by positivity]
  · have h₄ : 2*N^100 ≤ P := by
      have h := power_grows hn (by decide : 100 ≤ 151)
      linarith [show 0 < N^151 by positivity]
    unfold d sourceLength
    field_simp
    linarith

lemma excess_threshold {x N : ℝ} (hn : 2 ≤ N) (hx : N⁻¹ ≤ x^3) :
    N⁻¹ ≤ x := by
  have hp : 0 < N := by linarith
  have hle : (N⁻¹)^3 ≤ N⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ hp (grow hn (by decide))
  by_contra! h
  have hx' : 0 < x := by
    by_contra! hneg
    have hnn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hneg
    linarith [inv_pos.mpr hp]
  exact (pow_lt_pow_left₀ h hx'.le (by decide : 3 ≠ 0)).not_ge (hle.trans hx)

end Regular
end CriticalFlow
