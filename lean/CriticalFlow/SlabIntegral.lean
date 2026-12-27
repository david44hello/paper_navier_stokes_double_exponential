-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.CutoffError

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Slab

theorem box_measurable (a : ℝ) : MeasurableSet (box a) := (open_box a).measurableSet

theorem box_finite {a : ℝ} (ha : 1 ≤ a) : volume (box a) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (box_in_ball ha)) measure_ball_lt_top).ne

def volumeFactor := (100000 : ℝ)^3 * volume.real (ball (0 : Space) 1)

theorem box_measure {a : ℝ} (ha : 1 ≤ a) : volume.real (box a) ≤ volumeFactor*a^6 := by
  refine (measureReal_mono (box_in_ball ha) measure_ball_lt_top.ne).trans ?_
  have ha' : 0 < a := by linarith
  rw [Measure.real,Measure.addHaar_ball_of_pos volume _ (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [volumeFactor,Measure.real,Space]
  exact le_of_eq (by ring)

theorem loss_finite {a : ℝ} (ha : 1 ≤ a) (C P S : ℝ) :
    FiniteIntegral S (loss C P a) where
  space _ := (integrable_indicator_iff (box_measurable a)).mpr
    (integrableOn_const (hs := box_finite ha))
  time := by
    change IntegrableOn (fun _ : ℝ => ∫ x, loss C P a 0 x) (Icc 0 S) volume
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)

theorem loss_total {a S : ℝ} (hS : 0 ≤ S) (hs : S ≤ 1) (C P : ℝ) :
    total S (loss C P a) ≤
      volume.real (box a) * ((8*C*P^2)^2 * Real.exp (4*a)) := by
  unfold total loss
  rw [setIntegral_const,integral_indicator_const _ (box_measurable a)]
  simp only [smul_eq_mul,Real.volume_real_Icc_of_le hS,sub_zero]
  exact mul_le_of_le_one_left (by positivity) hs

variable {v : Velocity} {S P a b C : ℝ} {χ : Space → ℝ}

theorem positive_bulk (hS : S ≤ 1) (ha : 100 ≤ a) (hχ : Cutoff (box a) χ C)
    (v : Velocity) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    0 ≤ bulk S a (truncateSpace χ v) t x := by
  by_cases hx : x ∈ box a
  · have hW := (weight_bounds ha hS ht (box_subset_envelope a (subset_closure hx))).1
    have hp : 0 ≤ W S a t x := by linarith
    unfold bulk
    positivity
  · simp [bulk,(off_box hχ hx v t).1]

theorem observation {m d : ℝ} (hS : S ≤ 1) (ha : 100 ≤ a) (hm : 0 < m)
    (hd : 4 ≤ d) (hmd : 20 ≤ m*d) (hda : d ≤ m*a/4)
    (hχ : Cutoff (box a) χ C) (hv : Extended v S P a b) :
    Real.exp (a*m*d/2) * (∫ t in Icc 0 (S-m), energy (v t) (ball (d • direction 0) 1)) ≤
      total S (bulk S a (truncateSpace χ v)) := by
  let B := ball (d • direction 0) 1
  let f := bulk S a (truncateSpace χ v)
  have hi := finite_bulk S a (trunc_smooth hχ hv) (trunc_compact χ hv)
  have hp (t : ℝ) (ht : t ∈ Icc 0 S) : 0 ≤ ∫ x, f t x :=
    integral_nonneg (positive_bulk hS ha hχ v ht)
  have hs : Icc 0 (S-m) ⊆ Icc (0:ℝ) S := Icc_subset_Icc_right (by linarith)
  have hlow : (∫ t in Icc 0 (S-m), ∫ x, f t x) ≤ total S f :=
    setIntegral_mono_set hi.time (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hp t ht)
      (Eventually.of_forall fun _ => @hs _)
  apply le_trans _ hlow
  by_cases hi' : IntegrableOn (fun t => energy (v t) B) (Icc 0 (S-m)) volume
  · rw [← integral_const_mul]
    apply setIntegral_mono_on (hi'.const_mul _) (hi.time.mono_set hs) measurableSet_Icc
    intro t ht
    apply le_trans _ (setIntegral_le_integral (s := B) (hi.space t)
      (Eventually.of_forall (positive_bulk hS ha hχ v (hs ht))))
    have hc : Integrable (fun x => ‖v t x‖^2) volume :=
      (smooth_slice hv.sm t).continuous.norm.pow 2 |>.integrable_of_hasCompactSupport
        (compact_sq (compact_slice hv.compact t))
    unfold energy
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hc.integrableOn.const_mul _) (hi.space t).integrableOn
      measurableSet_ball
    intro x hx
    obtain ⟨hpl,hl⟩ := near_weight ha hS ht hm hd hmd hda hx
    have hx' := buffer (by linarith : 1 ≤ a) hpl (mem_ball_self (by norm_num))
    have hW := (weight_bounds ha hS (hs ht) (box_subset_envelope a (subset_closure hx'))).1
    have hz := (on_plateau hχ (by linarith) hpl v t).1
    rw [bulk,hz,mul_comm (Real.exp _)]
    exact mul_le_mul (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
      (Real.exp_le_exp.mpr hl) (Real.exp_pos _).le
      (mul_nonneg (by linarith) (sq_nonneg _))
  · rw [integral_undef hi',mul_zero]
    exact setIntegral_nonneg measurableSet_Icc (fun t ht => hp t (hs ht))

end Slab
end CriticalFlow
