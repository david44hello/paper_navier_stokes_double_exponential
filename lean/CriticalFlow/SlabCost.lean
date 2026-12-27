-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Flux

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Slab

def constant (C : ℝ) := 130000 + 77*C^2*volumeFactor

theorem constant_lower (C : ℝ) : 130000 ≤ constant C := by
  unfold constant volumeFactor
  exact le_add_of_nonneg_right (by positivity)

/-- Both volume loss terms can be covered by the same polynomial factor. -/
theorem volume_loss {P a : ℝ} (C : ℝ) (hp : 1 ≤ P) (ha : 100*(1+P^2) ≤ a) :
    volume.real (box a) * (13*C^2*P^2) +
      volume.real (box a) * ((8*C*P^2)^2*exp (4*a)) ≤
    constant C * a^10 * exp (4*a) := by
  have h₁ : 1 ≤ a := by nlinarith
  have h₂ : 1 ≤ exp (4*a) := one_le_exp_iff.mpr (by linarith)
  have h₃ : P^2 ≤ a^4 := by
    exact le_trans (by nlinarith : P^2 ≤ a) (le_self_pow₀ h₁ (by decide : 4 ≠ (0:ℕ)))
  have h₄ : (P^2)^2 ≤ a^4 := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have hV := box_measure h₁
  have hV' : 0 ≤ volumeFactor := by unfold volumeFactor; positivity
  have hx : 0 ≤ a := by linarith
  calc
    _ ≤ volumeFactor*a^6 * (13*C^2*a^4*exp (4*a)) +
        volumeFactor*a^6 * ((8*C)^2*a^4 * exp (4*a)) := by
      apply add_le_add
      · apply mul_le_mul hV _ (by positivity) (by positivity)
        exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 13*C^2)).trans
          (le_mul_of_one_le_right (by positivity) h₂)
      · rw [mul_pow (8*C)]
        gcongr
    _ = 77*C^2*volumeFactor * a^10 * exp (4*a) := by ring
    _ ≤ _ := by
      gcongr
      unfold constant
      linarith

theorem absorb_volume_loss {P a m d X Y : ℝ} (C : ℝ) (hp : 1 ≤ P)
    (ha : 100*(1+P^2) ≤ a) (hmd : 20 ≤ m*d) (hy : 0 ≤ Y)
    (h : exp (a*m*d/2)*X ≤ volume.real (box a) * (13*C^2*P^2) +
      130000 * exp (10001*a^2) * Y + volume.real (box a) * ((8*C*P^2)^2*exp (4*a))) :
    X ≤ constant C * a^10 * exp (-a*m*d/4) + constant C * exp (constant C*a^2)*Y := by
  have hc := constant_lower C
  have hc' : 0 ≤ constant C := by linarith
  have ha' : 0 ≤ a := by nlinarith
  have h₀ : 1 ≤ exp (a*m*d/2) := one_le_exp_iff.mpr (by
    linarith [mul_le_mul_of_nonneg_left hmd ha'])
  have h₁ : exp (4*a) ≤ exp (-a*m*d/4) * exp (a*m*d/2) := by
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hmd ha']
  have h₂ : 130000 * exp (10001*a^2)*Y ≤
      constant C * exp (constant C*a^2)*Y * exp (a*m*d/2) := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) h₀)
    gcongr
    linarith
  have h₃ := (volume_loss C hp ha).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ constant C*a^10))
  apply le_of_mul_le_mul_left _ (exp_pos (a*m*d/2))
  linarith only [h,h₂,h₃]

end Slab
end CriticalFlow
