-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch
public import CriticalFlow.SlabScalar

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! # The time-convex weight on the one-sided box -/

namespace Slab

def h (S t : ℝ) := (S-t) + (S-t)^2
def rate (S t : ℝ) := 1 + 2*(S-t)
def g (S a : ℝ) : Pressure := fun t x =>
  a * h S t * x 0 - q * (x 0)^2 - (q/a^2)*((x 1)^2+(x 2)^2)
def W (S a t : ℝ) (x : Space) := a*x 0 + a^2*h S t

theorem dx_coord (i j : Fin 3) (x : Space) :
    dx (fun y : Space => y j) i x = if i = j then 1 else 0 := by
  unfold dx
  rw [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j).fderiv]
  change direction i j = _
  simp [direction,EuclideanSpace.single,PiLp.single_apply,eq_comm]

private theorem d_coord (i j : Fin 3) (x : Space) :
    fderiv ℝ (fun y : Space => y j) x (direction i) = if i = j then 1 else 0 :=
  dx_coord i j x

set_option maxHeartbeats 1000000 in
theorem dg (S a t : ℝ) (i : Fin 3) :
    dx (g S a t) i = fun x =>
      if i = 0 then a*h S t - 2*q*x 0 else -2*(q/a^2)*x i := by
  funext x
  unfold g dx
  simp (disch := fun_prop) [fderiv_fun_sub, fderiv_fun_add, fderiv_fun_mul,
    fderiv_fun_pow, d_coord]
  fin_cases i <;> norm_num <;> ring

theorem ddg (S a t : ℝ) (i j : Fin 3) (x : Space) :
    dx (dx (g S a t) i) j x =
      if j = i then (if i = 0 then -2*q else -2*(q/a^2)) else 0 := by
  rw [dg]
  by_cases hi : i = 0
  · subst i
    simp (disch := fun_prop) [dx, fderiv_fun_sub,fderiv_fun_mul,d_coord]
    split <;> simp_all
  · simp (disch := fun_prop) [hi,dx,fderiv_fun_mul,d_coord]
    split <;> simp_all

theorem lap_g (S a t : ℝ) (x : Space) :
    lap (g S a t) x = -2*q - 4*(q/a^2) := by
  simp only [lap,ddg,Fin.sum_univ_succ]
  norm_num
  ring

theorem grad_g (S a t : ℝ) (x : Space) :
    ‖grad (g S a t) x‖^2 =
    (a*h S t-2*q*x 0)^2 + 4*(q/a^2)^2*((x 1)^2+(x 2)^2) := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp only [grad,dg,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  norm_num
  ring

theorem dt_h (S t : ℝ) : HasDerivAt (h S) (-rate S t) t := by
  have hd := (hasDerivAt_id' t).const_sub S
  convert hd.add (hd.pow 2) using 1
  · rfl
  · unfold rate
    ring

theorem dt_g (S a t : ℝ) (x : Space) :
    deriv (fun s => g S a s x) t = -a*rate S t*x 0 := by
  unfold g
  have hd := (((((dt_h S t).const_mul a).mul_const (x 0)).sub_const
    (q*(x 0)^2)).sub_const (q/a^2*((x 1)^2+(x 2)^2))).deriv
  rw [hd]
  ring

theorem formula (S a : ℝ) :
    intensity (g S a) = fun t x =>
      -a*rate S t*x 0 + 2*q + 4*(q/a^2) - (a*h S t - 2*q*x 0)^2 -
      4*(q/a^2)^2*((x 1)^2+(x 2)^2) := by
  funext t x
  rw [intensity,dt_g,lap_g,grad_g]
  ring

end Slab
end CriticalFlow
