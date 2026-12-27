-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.TransferField

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Gaussian

private theorem polynomial_transfer {D P c C : ℝ} (hc : 0 < c)
    (hp : 4 ≤ P) (hd : P ≤ D) (hC : 8 ≤ C) (hC' : (20000/c)^2 ≤ C) :
    Real.exp (-C * D^C) ≤ Real.exp (-((D^2/((c/P^2)/20000))^2)/4) := by
  have hp' : 0 < P := by linarith
  have hd' : 1 ≤ D := by linarith
  have h₁ : D^(8:ℕ) ≤ D^C := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hd' (by norm_num; linarith)
  have h₂ : D^2/((c/P^2)/20000) ≤ 20000/c*D^4 := by
    calc
      _ = 20000/c * D^2 * P^2 := by field_simp
      _ ≤ 20000/c * D^2 * D^2 := by gcongr
      _ = _ := by ring
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow,← pow_mul] at h₃
  have h₄ := mul_le_mul hC' h₁ (by positivity) (by linarith)
  rw [exp_le_exp]
  norm_num at h₃
  linarith [sq_nonneg (D^2/((c/P^2)/20000))]

/-- Quantitative transfer on one common subinterval for all target centers.
Time is chosen before the center and is independent of its distance. -/
theorem interval_transfer (tao : Tao43) (ext : SmoothExtension) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : Velocity) (k : Space) (P s₁ s₂ : ℝ),
      4 ≤ P → P⁻¹ ≤ s₂-s₁ → IntervalData w k P s₁ s₂ →
      ∃ t₃ t₄ : ℝ, s₁ ≤ t₃ ∧ t₄ ≤ s₂ ∧ P^(-C) ≤ t₄-t₃ ∧
      ∀ y : Space, ∀ t ∈ Icc t₃ t₄,
        exp (-C * (2+P+dist y k)^C) ≤ energy (w t) (ball y 1) := by
  obtain ⟨c,hc,hc',h⟩ := transfer_cost tao
  let C := max 8 ((20000/c)^2)
  have hC : 8 ≤ C := le_max_left _ _
  have hC' : (20000/c)^2 ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  intro w k P s₁ s₂ hp hlen hi
  have hp' : 0 < P := by linarith
  let T := c/P^2
  have ht : 0 < T := by unfold T; positivity
  have hwidth : P^(-C) ≤ s₂-T-(s₁+2*T) := by
    have h₁ : P^(-C) ≤ P^(-(2:ℝ)) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [rpow_neg hp'.le 2,rpow_two] at h₁
    have h₂ : (P^2)⁻¹ + 3*T ≤ P⁻¹ := by
      unfold T
      field_simp
      linarith
    linarith
  refine ⟨s₁+2*T,s₂-T,by linarith,by linarith,hwidth,?_⟩
  intro y s hs
  let D := 2+P+dist y k
  have hd : P ≤ D := by unfold D; linarith [dist_nonneg (x := y) (y := k)]
  obtain ⟨z,hz,he⟩ := construct_test ext hi hp ht hs y
  rw [← he]
  exact (polynomial_transfer hc hp hd hC hC').trans (h P D hp hd z hz)

end Gaussian
end CriticalFlow
