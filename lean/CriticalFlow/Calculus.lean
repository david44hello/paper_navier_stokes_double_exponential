-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inputs.Published

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

theorem smooth_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (dx f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_lap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) := by
  unfold lap
  exact ContDiff.sum (fun i _ => smooth_dx (smooth_dx hf i) i)

theorem gradient_sq (f : Space → ℝ) (x : Space) :
    ‖grad f x‖^2 = ∑ i, (dx f i x)^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp [grad]

theorem dx_exp {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    dx (fun x => exp (f x)) i = fun x => exp (f x) * dx f i x := by
  funext x
  unfold dx
  rw [fderiv_exp (hf.differentiable (by simp) x)]
  simp

theorem lap_exp {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) :
    lap (fun z => exp (f z)) x = (lap f x + ‖grad f x‖^2) * exp (f x) := by
  rw [gradient_sq,lap,lap,← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_exp hf i]
  have hd := hf.differentiable (by simp) x
  have hdi := (smooth_dx hf i).differentiable (by simp) x
  unfold dx at *
  rw [fderiv_fun_mul hd.exp hdi, fderiv_exp hd]
  simp
  ring

theorem dx_norm_sq {f : Space → Space} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    dx (fun x => ‖f x‖^2) i = fun x => 2 * inner ℝ (f x) (dx f i x) := by
  funext x
  unfold dx
  rw [(hf.differentiable (by simp) x).hasFDerivAt.norm_sq.fderiv]
  simp [two_mul,two_smul]

theorem lap_norm_sq {f : Space → Space} (hf : ContDiff ℝ ∞ f) (x : Space) :
    lap (fun y => ‖f y‖^2) x = 2*gradSq f x + 2*inner ℝ (f x) (lap f x) := by
  rw [gradSq,lap,lap,inner_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_norm_sq hf]
  have hd := hf.differentiable (by simp) x
  have hdi := (smooth_dx hf i).differentiable (by simp) x
  change fderiv ℝ (fun y => 2 * inner ℝ (f y) (dx f i y)) x (direction i) = _
  rw [fderiv_const_mul (hd.inner ℝ hdi) 2]
  change 2 * (fderiv ℝ (fun y => inner ℝ (f y) (dx f i y)) x (direction i)) = _
  rw [fderiv_inner_apply ℝ hd hdi]
  change 2 * (inner ℝ (f x) (dx (dx f i) i x) + inner ℝ (dx f i x) (dx f i x)) = _
  rw [real_inner_self_eq_norm_sq]
  ring

end CriticalFlow
