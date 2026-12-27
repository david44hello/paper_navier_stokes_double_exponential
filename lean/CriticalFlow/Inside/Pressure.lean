-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Window

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}
    {X t r l : ℝ} {y : Space}

lemma far_cost {D : ℝ} (s : Scales X r l)
    (hD : 0 < D) (hk : D*shellCoeff ≤ X) (ha : 2 ≤ A) (ha' : A ≤ X) :
    D*A^2* (∫ z : Space, (Ici (l/2)).indicator (fun d : ℝ => d^(-9:ℝ)) ‖z‖)^(1/3:ℝ)
      + 1 ≤ 2*X^3/l^2 := by
  rw [kernel_norm s.lp]
  have hx := s.hp
  have hl := s.lp
  have hA : 0 < A := by linarith
  have he : 1 ≤ X^3/l^2 := (one_le_div (by positivity)).mpr
    ((pow_le_one₀ hl.le s.le_one).trans (one_le_pow₀ s.one))
  calc
    _ = D*shellCoeff*A^2/l^2 + 1 := by ring
    _ ≤ X*X^2/l^2 + X^3/l^2 := by gcongr
    _ = _ := by ring

theorem window_pressure {D : ℝ} (cz : LocalRiesz c.T D) (f : Flow c U P A R)
    (s : Scales X r l) (w : GoodWindow R y t r l)
    (hD : 0 < D) (hd : D ≤ X) (hk : D*shellCoeff ≤ X)
    (ha' : A ≤ X) (hvol : ballVolume ≤ X)
    (hsmall : ∀ σ ∈ Icc (-1:ℝ) 0, ∀ z ∈ ball (0:Space) R, ‖f.b σ z‖ ≤ 1)
    (h : localMass U (radiusSet y t r l) ≤ 8*(r^2/X^4)) :
    pMass (modified f) (cylinder y t r) ≤ 36*X*(r^2/X^4) := by
  have hr := s.pos
  have hx := s.hp
  have hl := s.lp
  have hR : 0 < R := by linarith [f.data.hR100]
  have hA : 0 < A := by linarith [f.data.hA]
  obtain ⟨q,hqi,hq,hfar⟩ := cz U f.q A R hR hA f.data.sol.velocity f.data.P₀_smooth
    f.data.crit f.data.P₀_riesz y t r l w
  obtain ⟨_,_,_,ht,hy⟩ := w
  have hsub := (closedBall_subset_closedBall (by linarith [s.order] : r ≤ l)).trans hy
  have hQ : MeasurableSet (cylinder y t r) := measurableSet_Ioo.prod measurableSet_ball
  have hpi : IntegrableOn (fun z => |modified f z.1 z.2|^(3/2:ℝ)) (cylinder y t r) :=
    (window_integral ht hsub (f.mod_cont.abs.rpow_const
      (fun _ _ => Or.inr (by norm_num : (0:ℝ) ≤ 3/2)))).1
  let F := 2*X^3/l^2
  have hfi : IntegrableOn (fun _ : ℝ × Space => 4*F^(3/2:ℝ)) (cylinder y t r) :=
    integrableOn_const (cylinder_finite _ _ _ _)
  have hpt : ∀ᵐ z ∂volume.restrict (cylinder y t r),
      |modified f z.1 z.2|^(3/2:ℝ) ≤ 4*|q z.1 z.2|^(3/2:ℝ) + 4*F^(3/2:ℝ) := by
    filter_upwards [hfar,ae_restrict_mem hQ] with z hz hz'
    have h₁ := hsmall _ (ht (Ioo_subset_Icc_self hz'.1)) _ (hsub (ball_subset_closedBall hz'.2))
    apply three_half_sum
    unfold modified
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add hz ?_).trans
      (far_cost s hD hk f.data.hA ha'))
    rw [abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (f.b z.1 z.2)]
  have hsum := integral_mono_ae hpi ((hqi.const_mul 4).add hfi) hpt
  have hvol' : volume.real (cylinder y t r) = r^2*(r^3*ballVolume) := cylinder_volume t y hr
  rw [integral_add' (hqi.const_mul 4) hfi,integral_const_mul,setIntegral_const,smul_eq_mul,hvol'] at hsum
  have hbound : pMass q (cylinder y t r) ≤ X*(8*(r^2/X^4)) :=
    hq.trans (mul_le_mul hd h (integral_nonneg fun _ => by positivity) hx.le)
  have h₁ : F^(3/2:ℝ)*(r^2*(r^3*ballVolume)) ≤ X*(r^2/X^4) :=
    (s.far ballVolume_pos.le hvol).trans (le_mul_of_one_le_left (by positivity) s.one)
  unfold pMass at *
  linarith only [hsum,hbound,h₁]

theorem local_test {D ε C : ℝ} (cz : LocalRiesz c.T D)
    (crit : SmallCriterion c ε C) (f : Flow c U P A R)
    (s : Scales X r l) (w : GoodWindow R y t r l)
    (hD : 0 < D) (hd : D ≤ X) (hk : D*shellCoeff ≤ X)
    (ha' : A ≤ X) (hvol : ballVolume ≤ X)
    (hsmall : ∀ σ ∈ Icc (-1:ℝ) 0, ∀ z ∈ ball (0:Space) R, ‖f.b σ z‖ ≤ 1)
    (hs : 2*c.B*(4*Real.pi/3)^(1/6:ℝ) ≤ X)
    (he : X⁻¹ ≤ ε)
    (h : localMass U (radiusSet y t r l) ≤ r^2/X^4 ∨
      localMass f.V (radiusSet y t r l) ≤ r^2/X^4) :
    ∀ σ ∈ Ioc (t-(r/2)^2) t, ∀ z ∈ ball y (r/2), ‖U σ z‖ ≤ C/r := by
  have hx := s.hp
  have hr := s.pos
  obtain ⟨hu,hv⟩ := window_mass f s w hvol hsmall h
  have hp := window_pressure cz f s w hD hd hk ha' hvol hsmall hu
  have hbound : 36*X*(r^2/X^4) ≤ ε*r^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    field_simp
    nlinarith [s.large]
  refine crit f y t r l w ?_ (hv.trans (le_trans ?_ hbound)) (hp.trans hbound)
  · have hratio : A/R ≤ 1 := (div_le_one (by linarith [f.data.hR100])).mpr f.data.hRA
    have hb := c.bpos
    calc
      _ = (r*(2*c.B*(4*Real.pi/3)^(1/6:ℝ)))*(A/R) := by ring
      _ ≤ r*X := (mul_le_of_le_one_right (by positivity) hratio).trans
        (mul_le_mul_of_nonneg_left hs hr.le)
      _ ≤ (X^40)⁻¹*X := mul_le_mul_of_nonneg_right s.small hx.le
      _ ≤ X⁻¹ := by field_simp; exact one_le_pow₀ s.one
      _ ≤ _ := he
  · exact mul_le_mul_of_nonneg_right (by linarith [s.large]) (by positivity)

end Inside
end CriticalFlow
