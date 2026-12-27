-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.WeightBounds

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Slab

theorem hess_lower {a : ℝ} (ha : 1 ≤ a) (S t : ℝ) (w : Space → Space) (x : Space) :
    -2*q*gradSq w x ≤ hessianPair (g S a t) w x := by
  have ha' : 1 ≤ a^2 := by nlinarith
  have hq : 0 < q := by unfold q; norm_num
  have hle : q / a^2 ≤ q := div_le_self hq.le ha'
  simp only [gradSq,hessianPair,Fin.sum_univ_succ,ddg,real_inner_self_eq_norm_sq]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg ‖dx w 1 x‖),
    mul_le_mul_of_nonneg_right hle (sq_nonneg ‖dx w 2 x‖)]

def commutator (w : Velocity) (φ : Pressure) (t : ℝ) (x : Space) : ℝ :=
  backward (intensity φ) t x / 2 * ‖w t x‖^2 +
    2*hessianPair (φ t) (w t) x - ‖backward w t x‖^2/2

def squareDensity (w : Velocity) (φ : Pressure) (t : ℝ) (x : Space) : ℝ :=
  2*gradSq (w t) x + intensity φ t x * ‖w t x‖^2 +
    2*inner ℝ (w t x) (backward w t x)

/-- Adding 4q times the square identity restores the positive gradient
term despite the negative spatial Hessian of the weight. -/
theorem coercive {a S t : ℝ} {x : Space} (ha : 100 ≤ a) (hS : S ≤ 1)
    (ht : t ∈ Icc 0 S) (hx : x ∈ envelope a) (w : Velocity) :
    4*q*gradSq (w t) x + W S a t x / 2 * ‖w t x‖^2 - ‖backward w t x‖^2 ≤
      commutator w (g S a) t x + 4*q * squareDensity w (g S a) t x := by
  obtain ⟨hw,hf,hl⟩ := weight_bounds ha hS ht hx
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hf).1 (sq_nonneg ‖w t x‖)
  have h₂ := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖w t x‖)
  have h₃ := hess_lower (by linarith : 1 ≤ a) S t (w t) x
  have h₄ := mul_le_mul_of_nonneg_right (ha.trans hw) (sq_nonneg ‖w t x‖)
  have h₅ := (abs_le.mp (abs_real_inner_le_norm (w t x) (backward w t x))).1
  have h₆ := sq_nonneg (‖backward w t x‖ - 8*q*‖w t x‖)
  unfold commutator squareDensity
  unfold q at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg ‖w t x‖]

/-- Absorb drift and stretching while leaving the cutoff cost explicit. -/
theorem absorb {a S t b P cost : ℝ} {x : Space} (ha : 100*(1+P^2) ≤ a)
    (hS : S ≤ 1) (ht : t ∈ Icc 0 S) (hx : x ∈ envelope a) (w : Velocity)
    (hb : 3*b^2 ≤ 2*q)
    (hL : ‖backward w t x‖^2 ≤ 3*b^2*gradSq (w t) x + 3*P^2*‖w t x‖^2 + cost) :
    W S a t x / 4 * ‖w t x‖^2 - cost ≤
      commutator w (g S a) t x + 4*q * squareDensity w (g S a) t x := by
  have ha' : 100 ≤ a := by nlinarith
  apply le_trans _ (coercive ha' hS ht hx w)
  have hw := (weight_bounds ha' hS ht hx).1
  have hn : 0 ≤ gradSq (w t) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right hb hn
  have h₂ := mul_le_mul_of_nonneg_right (ha.trans hw) (sq_nonneg ‖w t x‖)
  have h₃ := mul_nonneg (sq_nonneg P) (sq_nonneg ‖w t x‖)
  unfold q at *
  linarith only [hn,h₁,h₂,h₃,hL,sq_nonneg ‖w t x‖]

end Slab
end CriticalFlow
