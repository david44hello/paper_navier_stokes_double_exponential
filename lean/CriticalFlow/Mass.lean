-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Definitions

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

private theorem cubic_point {δ x : ℝ} (hd : 0 ≤ δ) (hx : 0 ≤ x) :
    δ * x^2 ≤ δ^3 + x^3 := by
  rcases le_total x δ with h|h
  · have : δ * x^2 ≤ δ * δ^2 := by gcongr
    linarith [pow_nonneg hx 3]
  · have : δ * x^2 ≤ x * x^2 := by gcongr
    linarith [pow_nonneg hd 3]

private theorem volume_cost {K V : ℝ} (hK : 2 ≤ K) (hV : 0 ≤ V) :
    2 * (V * K^3 * exp (-((V+3)*K))^3) ≤ exp (-((V+3)*K)) * exp (-K) := by
  have hk : 0 < K := by linarith
  have h1 : 2*V ≤ exp (2*V) := by linarith [add_one_le_exp (2*V)]
  have h2 : K ≤ exp K := by linarith [add_one_le_exp K]
  calc
    _ = 2*V * K^3 * exp (-((V+3)*K))^3 := by ring
    _ ≤ exp (2*V) * (exp K)^3 * exp (-((V+3)*K))^3 := by gcongr
    _ ≤ _ := by
      rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      push_cast
      nlinarith [mul_nonneg hV (show 0 ≤ K-2 by linarith)]

private theorem ball_volume (x : Space) {R : ℝ} (hR : 0 < R) :
    volume.real (ball x R) = R^3 * volume.real (ball (0 : Space) 1) := by
  simp [Measure.real, Measure.addHaar_ball_of_pos volume x hR,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal, hR.le, Space]

/-- A scale-independent cubic mass follows from the rescaled quadratic mass.
The proof splits at a speed of order exp(-D K)/r and integrates a cubic inequality. -/
theorem cubic_of_energy :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (v : Space → Space) (x : Space) (r K : ℝ) (S : Set Space),
      0 < r → 2 ≤ K → S ⊆ ball x (K*r) →
      IntegrableOn (fun y => ‖v y‖^3) S volume →
      r * exp (-K) ≤ energy v S → exp (-(D*K)) ≤ cubeMass v S := by
  let V := volume.real (ball (0 : Space) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨V+5, by linarith, ?_⟩
  intro v x r K S hr hK hS hi hE
  have hK0 : 0 < K := by linarith
  have h2 : IntegrableOn (fun y => ‖v y‖^2) S volume := by
    by_contra h
    unfold energy at hE
    rw [integral_undef h] at hE
    exact (not_lt_of_ge hE) (by positivity)
  let b := exp (-((V+3)*K))
  let δ := b/r
  have hb : 0 < b := exp_pos _
  have hd : 0 < δ := div_pos hb hr
  have hm : volume S ≠ ⊤ := (measure_mono hS |>.trans_lt measure_ball_lt_top).ne
  have hvol : volume.real S ≤ (K*r)^3 * V := by
    rw [← show volume.real (ball x (K*r)) = (K*r)^3 * V from ball_volume x (by positivity)]
    exact measureReal_mono hS measure_ball_lt_top.ne
  have hδ : IntegrableOn (fun _ : Space => δ^3) S volume := integrableOn_const (hs := hm)
  have hsum : Integrable (fun y => δ^3 + ‖v y‖^3) (volume.restrict S) := by
    simpa only [Pi.add_def] using (Integrable.add hδ hi)
  have hmass : b * exp (-K) ≤ V * K^3 * b^3 + cubeMass v S := by
    calc
      _ = δ * (r * exp (-K)) := by dsimp [δ]; field_simp
      _ ≤ δ * energy v S := by gcongr
      _ = ∫ y in S, δ * ‖v y‖^2 := by rw [integral_const_mul]; rfl
      _ ≤ ∫ y in S, δ^3 + ‖v y‖^3 :=
        integral_mono (h2.const_mul δ) hsum
          (fun y => cubic_point hd.le (norm_nonneg _))
      _ = volume.real S * δ^3 + cubeMass v S := by
        rw [integral_add hδ hi, setIntegral_const, smul_eq_mul]
        rfl
      _ ≤ (K*r)^3 * V * δ^3 + cubeMass v S := by gcongr
      _ = _ := by dsimp [δ]; field_simp
  have hc : 2 * exp (-((V+5)*K)) ≤ b * exp (-K) := by
    calc
      _ ≤ exp K * exp (-((V+5)*K)) := by
        gcongr
        linarith [add_one_le_exp K]
      _ = _ := by unfold b; rw [← exp_add, ← exp_add]; congr 1; ring
  have hv : 2 * (V * K^3 * b^3) ≤ b * exp (-K) := volume_cost hK hV
  linarith

end CriticalFlow
