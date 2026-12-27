-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Temporal
public import CriticalFlow.Coercivity

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

theorem compact_lap {f : Space → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (lap f) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  have hh (i : Fin 3) := hasCompactSupport_iff_eventuallyEq.mp (compact_dx (compact_dx hc i) i)
  filter_upwards [eventually_all.mpr hh] with x hx
  exact Finset.sum_eq_zero (fun i _ => hx i)

theorem compact_sq {X : Type} [TopologicalSpace X] {f : X → Space} (hc : HasCompactSupport f) :
    HasCompactSupport (fun x => ‖f x‖^2) := by
  rw [hasCompactSupport_iff_eventuallyEq] at *
  filter_upwards [hc] with x hx
  simp [hx]

namespace Slab

def weightedSq (w : Velocity) (φ : Pressure) (t : ℝ) (x : Space) :=
  ‖w t x‖^2 * exp (φ t x)

theorem smooth_weightedSq {w : Velocity} {φ : Pressure}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hg : ContDiff ℝ ∞ (Function.uncurry φ)) :
    ContDiff ℝ ∞ (Function.uncurry (weightedSq w φ)) :=
  (hw.norm_sq ℝ).mul hg.exp

theorem compact_weightedSq {w : Velocity} (φ : Pressure)
    (hc : HasCompactSupport (Function.uncurry w)) :
    HasCompactSupport (Function.uncurry (weightedSq w φ)) :=
  HasCompactSupport.mul_right (f' := fun z : ℝ × Space => exp (φ z.1 z.2)) (compact_sq hc)

/-- The two spatial divergence terms which cancel by Green's identity. -/
theorem square_point {w : Velocity} {φ : Pressure}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hg : ContDiff ℝ ∞ (Function.uncurry φ))
    (t : ℝ) (x : Space) :
    squareDensity w φ t x * exp (φ t x) =
      dt (weightedSq w φ) t x - ‖w t x‖^2 * lap (fun y => exp (φ t y)) x +
        lap (fun y => ‖w t y‖^2) x * exp (φ t x) := by
  have ht := ((smooth_time hw x).differentiable (by simp) t).hasDerivAt
  have hp := ((smooth_time hg x).differentiable (by simp) t).hasDerivAt
  have he : dt (weightedSq w φ) t x = 2 * inner ℝ (w t x) (dt w t x) * exp (φ t x) +
      ‖w t x‖^2 * (exp (φ t x) * dt φ t x) := (ht.norm_sq.mul hp.exp).deriv
  rw [lap_exp (smooth_slice hg t),lap_norm_sq (smooth_slice hw t),he]
  unfold squareDensity intensity backward dt
  rw [inner_add_right]
  ring

theorem square_spatial {w : Velocity} {φ : Pressure}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hg : ContDiff ℝ ∞ (Function.uncurry φ))
    (hc : HasCompactSupport (Function.uncurry w)) (t : ℝ) :
    (∫ x, squareDensity w φ t x * exp (φ t x)) = ∫ x, dt (weightedSq w φ) t x := by
  have hF := (smooth_slice hw t).norm_sq ℝ
  have hG := (smooth_slice hg t).exp
  have hFc := compact_sq (compact_slice hc t)
  have h₁ := mul_integrable hF (smooth_lap hG) hFc
  have h₂ := mul_integrable (smooth_lap hF) hG (compact_lap hFc)
  have hy := smooth_weightedSq hw hg
  have hi : Integrable (dt (weightedSq w φ) t) volume :=
    (smooth_slice (smooth_dt hy) t).continuous.integrable_of_hasCompactSupport
      (compact_slice (compact_dt hy (compact_weightedSq φ hc)) t)
  simp_rw [square_point hw hg]
  have hint : Integrable (fun x => dt (weightedSq w φ) t x -
      ‖w t x‖^2 * lap (fun y => exp (φ t y)) x) volume := by
    simpa only [Pi.sub_def] using hi.sub h₁
  rw [integral_add hint h₂, integral_sub hi h₁, spatial_green hF hG hFc, sub_add_cancel]

/-- Weighted square identity including both temporal faces, proved by
spatial integration by parts and the fundamental theorem of calculus. -/
theorem square_identity {w : Velocity} {φ : Pressure}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hg : ContDiff ℝ ∞ (Function.uncurry φ))
    (hc : HasCompactSupport (Function.uncurry w)) {S : ℝ} (hS : 0 ≤ S) :
    (∫ t in Icc 0 S, ∫ x, squareDensity w φ t x * exp (φ t x)) =
    (∫ x, weightedSq w φ S x) - ∫ x, weightedSq w φ 0 x := by
  simp_rw [square_spatial hw hg hc]
  exact time_pair (smooth_weightedSq hw hg) (compact_weightedSq φ hc) hS

end Slab
end CriticalFlow
