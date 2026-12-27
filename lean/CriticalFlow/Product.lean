-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Temporal

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

theorem dx_product {f : Space → ℝ} {v : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
    dx (fun x => f x • v x) i = fun x => f x • dx v i x + dx f i x • v x := by
  funext x
  unfold dx
  rw [fderiv_fun_smul (hf.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  rfl

theorem second_product {f : Space → ℝ} {v : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hv : ContDiff ℝ ∞ v) (i : Fin 3) (x : Space) :
    dx (dx (fun y => f y • v y) i) i x =
      f x • dx (dx v i) i x + dx (dx f i) i x • v x + (2 * dx f i x) • dx v i x := by
  rw [dx_product hf hv i]
  have h₁ : DifferentiableAt ℝ (fun y => f y • dx v i y) x := (hf.smul (smooth_dx hv i)).differentiable (by simp) x
  have h₂ : DifferentiableAt ℝ (fun y => dx f i y • v y) x := ((smooth_dx hf i).smul hv).differentiable (by simp) x
  have hs : dx (fun y => f y • dx v i y + dx f i y • v y) i x =
      dx (fun y => f y • dx v i y) i x + dx (fun y => dx f i y • v y) i x := by
    unfold dx at *
    rw [fderiv_fun_add h₁ h₂]
    rfl
  rw [hs,dx_product hf (smooth_dx hv i),dx_product (smooth_dx hf i) hv]
  module

theorem lap_product {f : Space → ℝ} {v : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hv : ContDiff ℝ ∞ v) (x : Space) :
    lap (fun y => f y • v y) x =
      f x • lap v x + lap f x • v x + ∑ i, (2*dx f i x) • dx v i x := by
  unfold lap
  simp_rw [second_product hf hv,Finset.sum_add_distrib,Finset.sum_smul,Finset.smul_sum]

def truncateSpace (χ : Space → ℝ) (v : Velocity) : Velocity :=
  fun t x => χ x • v t x

theorem backward_product {χ : Space → ℝ} {v : Velocity}
    (hf : ContDiff ℝ ∞ χ) (hv : ContDiff ℝ ∞ (Function.uncurry v)) (t : ℝ) (x : Space) :
    backward (truncateSpace χ v) t x =
      χ x • backward v t x + lap χ x • v t x +
      ∑ i, (2 * dx χ i x) • dx (v t) i x := by
  unfold backward truncateSpace
  rw [deriv_fun_const_smul (χ x) ((smooth_time hv x).differentiable (by simp) t),
    lap_product hf (smooth_slice hv t),smul_add]
  abel

end CriticalFlow
