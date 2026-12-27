-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Weight
public import CriticalFlow.Geometry

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Slab

set_option maxHeartbeats 1200000

theorem dF (S a t : ℝ) (i : Fin 3) :
    dx (intensity (g S a) t) i = fun x =>
      if i = 0 then -a*rate S t + 4*q*(a*h S t - 2*q*x 0)
      else -8*(q/a^2)^2*x i := by
  rw [formula]
  unfold dx
  funext x
  have d_coord (k j : Fin 3) :
      fderiv ℝ (fun y : Space => y j) x (direction k) = if k = j then 1 else 0 :=
    dx_coord k j x
  simp (disch := fun_prop) [fderiv_fun_sub,fderiv_fun_add,fderiv_fun_mul,
    fderiv_fun_pow,d_coord]
  fin_cases i <;> norm_num <;> ring

theorem lap_F (S a t : ℝ) (x : Space) :
    lap (intensity (g S a) t) x = -8*q^2 - 16*(q/a^2)^2 := by
  have d_coord (k j : Fin 3) :
      fderiv ℝ (fun y : Space => y j) x (direction k) = if k = j then 1 else 0 :=
    dx_coord k j x
  simp only [lap,Fin.sum_univ_succ,dF]
  norm_num
  simp (disch := fun_prop) [dx,fderiv_fun_sub,fderiv_fun_mul,
    fderiv_fun_pow,d_coord]
  ring

theorem dt_F (S a t : ℝ) (x : Space) :
    deriv (fun s => intensity (g S a) s x) t =
      2*a*x 0 + 2*a^2*h S t*rate S t - 4*q*a*rate S t*x 0 := by
  rw [formula]
  have hp : HasDerivAt (rate S) (-2) t := by
    convert (((hasDerivAt_id' t).const_sub S).const_mul 2).const_add 1 using 1
    · rfl
    · norm_num
  have h₁ := ((((hp.const_mul (-a)).mul_const (x 0)).add_const (2*q)).add_const (4*(q/a^2)))
  have h₂ := (((dt_h S t).const_mul a).sub_const (2*q*x 0)).pow 2
  have h₃ := ((h₁.sub h₂).sub_const (4*(q/a^2)^2*((x 1)^2+(x 2)^2))).deriv
  convert h₃ using 1
  ring

theorem weight_bounds {S a t : ℝ} {x : Space} (ha : 100 ≤ a) (hS : S ≤ 1)
    (ht : t ∈ Icc 0 S) (hx : x ∈ envelope a) :
    a ≤ W S a t x ∧ |intensity (g S a) t x| ≤ 6 * W S a t x ∧
    1.9 * W S a t x ≤ backward (intensity (g S a)) t x := by
  have hh : 0 ≤ S-t := sub_nonneg.mpr ht.2
  have hh' : S-t ≤ 1 := by linarith [ht.1]
  have h₀ : 0 ≤ h S t := by unfold h; positivity
  have h₁ : h S t ≤ 2 := by unfold h; nlinarith
  have h₂ : 1 ≤ rate S t := by unfold rate; linarith
  have h₃ : rate S t ≤ 3 := by unfold rate; linarith
  obtain ⟨hz,hz',hu⟩ := hx
  have hle := slab_coefficients ha hz hz' (by positivity : 0 ≤ x 1^2 + x 2^2)
    hu h₀ h₁ h₂ h₃
  have h₄ : (q/a^2)^2 = q^2/a^4 := by rw [div_pow,← pow_mul]
  refine ⟨?_,?_,?_⟩
  · unfold W
    nlinarith [mul_nonneg (sq_nonneg a) h₀]
  · rw [formula,h₄]
    dsimp only [W,q] at *
    convert hle.1 using 2
    ring
  · rw [backward,dt_F,lap_F,h₄]
    dsimp only [W,q] at *
    convert hle.2 using 1
    ring

end Slab
end CriticalFlow
