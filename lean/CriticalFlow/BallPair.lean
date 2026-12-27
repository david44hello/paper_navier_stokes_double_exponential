-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Neighbors

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open Real

namespace Counting

/-- Simultaneous bounds for the velocity and a pressure representative,
both on a double ball at the same center. -/
def PairAt (u : Velocity) (p : Pressure) (k : Site) (x X : ℝ) : Prop :=
  cubic u (tube k 2 x) ≤ X ∧
    ∃ h : ℝ → ℝ, ContDiffOn ℝ ∞ h (Ioo (-1) 0) ∧
      IntegrableOn (density (gauge p h) (3/2)) (tube k 2 x) ∧
      pressureSize (gauge p h) (tube k 2 x) ≤ X

def Pairs (W C K : ℝ) : Prop :=
  ∀ {u p g E a ε R t}, ShellData u p g E a ε R t W C →
    ∀ x ∈ Icc (-1) t, ∀ k : Site, ‖point k‖ ≤ R →
    PairAt u p k x (K*(E x + (ε+a^2)))

theorem paired_estimates (pr : PressureRow) {W C : ℝ} (hw : 0 < W) (hc : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ Pairs W C K := by
  obtain ⟨P,hp,H⟩ := pr
  have hp' : 0 < P := by linarith
  have hc' : 0 < C := by linarith
  refine ⟨(1+256*W)*C + P*(W*C+16*C*(W+1)),by positivity,?_⟩
  intro u p g E a ε R t d x hx k hk
  obtain ⟨hi,he⟩ := d.row_estimate hx hk
  obtain ⟨h,hh,hi',hp''⟩ := H u p d.flow k x (d.active hx) hi
  have h₁ := d.env.nn x hx
  have h₂ := d.ep
  have hnn : 0 ≤ E x + (ε+a^2) := by positivity
  refine ⟨(d.cubic_double hx hk).trans (mul_le_mul_of_nonneg_right
     (le_add_of_nonneg_right (by positivity)) hnn),h,hh,hi',hp''.trans ?_⟩
  rw [add_mul, mul_assoc P]
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left he hp'.le)

theorem sqrt_mul_self_pow {X : ℝ} (hx : 0 ≤ X) : √X * X = X^(3/2:ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_add_one' hx (by norm_num : (1/2:ℝ) + 1 ≠ 0)]
  norm_num

/-- Joint cost of the cubic and pressure fluxes. -/
theorem flux_cost {D : ℝ} (H : HolderOnBalls D) {u : Velocity} {q : Pressure} {S : Region}
    (hi : IntegrableOn (density u 3) S) (hi' : IntegrableOn (density q (3/2)) S)
    {X : ℝ} (hu : cubic u S ≤ X) (hq : pressureSize q S ≤ X) :
    moment u 3 S + flux u q S ≤ 2 * X^(3/2:ℝ) := by
  have hn := (cubic_nn _ _).trans hu
  have hn' : 0 ≤ pressureSize q S := rpow_nonneg (moment_nn _ _ _) _
  rw [← cubic_pow, two_mul]
  refine add_le_add (rpow_le_rpow (cubic_nn _ _) hu (by norm_num)) ?_
  refine (H.pairing _ _ _ hi hi').trans ?_
  rw [← sqrt_mul_self_pow hn]
  exact mul_le_mul (sqrt_le_sqrt hu) hq hn' (sqrt_nonneg _)

theorem test_estimate (half : HalfScaleNorms) {W C K : ℝ} (hK : 0 < K) (pair : Pairs W C K) :
    ∃ N : ℝ, 0 < N ∧ ∀ {u p g E a ε R t}, ShellData u p g E a ε R t W C →
      ∃ h : ℝ → ℝ, ContDiffOn ℝ ∞ h (Ioo (-1) 0) ∧
        normalizedTest u p t h ≤ rate N (E t + (ε+a^2)) := by
  obtain ⟨D,hD,H⟩ := half
  have hd : 0 < D := by linarith
  refine ⟨D*(√K+K),by positivity,?_⟩
  intro u p g E a ε R t d
  have ht := d.time
  have ht' : t ∈ Icc (-1:ℝ) t := ⟨by linarith [ht.1],le_rfl⟩
  have hR : ‖point 0‖ ≤ R := by simpa using (show 0 ≤ R by linarith [d.radius])
  obtain ⟨hc,h,hh,hi,hq⟩ := pair d t ht' 0 hR
  obtain ⟨h₁,h₂⟩ := H t ht u (gauge p h)
    (d.flow.velocity.continuousOn.mono (fun _ hz => ⟨⟨hz.1.1.le,hz.1.2.trans ht.2⟩,trivial⟩))
    (pressure_cont d.flow.pressure hh ht.2 _ _)
    (local_integrable d.flow.velocity (d.active ht') (by norm_num) _ _) hi
  let X := E t + (ε+a^2)
  have hx : 0 ≤ X := add_nonneg (d.env.nn t ht') (add_nonneg d.ep.le (sq_nonneg _))
  refine ⟨h,hh,(add_le_add h₁ h₂).trans ?_⟩
  calc
    _ ≤ D*√(K*X) + D*(K*X) :=
      add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hc) hd.le)
        (mul_le_mul_of_nonneg_left hq hd.le)
    _ ≤ D*(√K+K)*(√X+X) := by
      rw [Real.sqrt_mul hK.le]
      linarith only [show 0 ≤ D*√K*X by positivity,show 0 ≤ D*K*√X by positivity]

end Counting
end CriticalFlow
