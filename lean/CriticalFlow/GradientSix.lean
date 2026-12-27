-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.BallAnalysis
public import CriticalFlow.Solenoidal

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Counting

lemma grad_nn (v : Space → Space) (x : Space) : 0 ≤ gradSq v x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gradient_nn (v : Space → Space) (S : Set Space) : 0 ≤ gradientMass v S :=
  integral_nonneg fun _ => grad_nn _ _

theorem gradient_integrable {u : Velocity} {p : Pressure} {T s : ℝ}
    (hu : ClassicalFlow u p (Ico 0 T)) (hs : s ∈ Ico 0 T) :
    Integrable (gradSq (u s)) volume := by
  have hi : Integrable (fun x => ‖fderiv ℝ (u s) x‖^2) volume := by
    simpa only [norm_iteratedFDeriv_one] using hu.integrable_norm_iteratedFDeriv_sq hs 1
  have hc := (hu.contDiff_slice hs).continuous_fderiv (by simp)
  have hg : Continuous (gradSq (u s)) := by
    exact continuous_finsetSum _ fun i _ => (hc.clm_apply continuous_const).norm.pow 2
  refine (hi.const_mul 3).mono' hg.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (grad_nn _ _)]
  calc
    _ ≤ ∑ _i : Fin 3, ‖fderiv ℝ (u s) y‖^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simpa [dx,Truncation.norm_direction] using (fderiv ℝ (u s) y).le_opNorm (direction i)
    _ = _ := by simp

theorem tail_six {v : Space → Space} (hv : Continuous v)
    (hi : Integrable (fun y => ‖v y‖^6) volume) (h₂ : Integrable (fun y => ‖v y‖^2) volume)
    {b : ℝ} (hb : 0 < b) : b^4 * tailEnergy v b ≤ sixthMass v univ := by
  let A := {x | b < ‖v x‖}
  have hm : MeasurableSet A := measurableSet_lt measurable_const hv.norm.measurable
  unfold tailEnergy energy sixthMass
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x in A, ‖v x‖^6 := by
      refine setIntegral_mono_on (h₂.integrableOn.const_mul _) hi.integrableOn hm ?_
      intro y hy
      calc
        _ ≤ ‖v y‖^4 * ‖v y‖^2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (le_of_lt hy) 4) (sq_nonneg _)
        _ = _ := by ring
    _ ≤ _ := setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall (subset_univ _))

def volCost := (8*(Real.pi*4/3))^(2/3:ℝ)

theorem volCost_pos : 0 < volCost := by unfold volCost; positivity

/-- The squared L⁶ cost of an energy charge in a small ball. -/
theorem local_six {v : Space → Space} (hv : Continuous v)
    (hi : Integrable (fun y => ‖v y‖^6) volume)
    {r : ℝ} (hr : 0 < r) {y : Space} {B : Set Space} (hb : ball y (2*r) ⊆ B) :
    energy v (ball y (2*r)) ≤ volCost*r^2 * sixthMass v B^(1/3:ℝ) := by
  let A := ball y (2*r)
  let μ := volume.restrict A
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h3 : MemLp (fun x => ‖v x‖^2) (ENNReal.ofReal 3) μ := by
    have hm : AEStronglyMeasurable (fun x => ‖v x‖^2) μ :=
      (hv.norm.pow 2).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff (p := ENNReal.ofReal 3) hm (by norm_num)
      ENNReal.ofReal_ne_top]
    have he : (fun x => ‖‖v x‖^2‖ ^ (ENNReal.ofReal 3).toReal) = fun x => ‖v x‖^6 := by
      funext x
      rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofReal (by norm_num)]
      norm_num
      ring
    rw [he]
    exact hi.integrableOn
  have hpq : (3/2:ℝ).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall (fun _ => zero_le_one (α := ℝ)))
    (Eventually.of_forall fun x => sq_nonneg _) (memLp_const (1:ℝ)) h3
  have hv' : (∫ _x in A, (1:ℝ) ^ (3/2:ℝ)) ^ (1/(3/2):ℝ) = volCost*r^2 := by
    rw [one_rpow,setIntegral_const,smul_eq_mul,mul_one,Measure.real,
      EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      show (2*r)^3*(Real.pi*4/3) = 8*(Real.pi*4/3)*r^3 by ring,
      show (1/(3/2):ℝ) = 2/3 by norm_num,mul_rpow (by positivity) (by positivity),
      ← rpow_natCast r 3, ← rpow_mul hr.le]
    norm_num [volCost]
  have h6 : (∫ x in A, (‖v x‖^2)^(3:ℝ)) ≤ sixthMass v B := by
    have he (x : Space) : (‖v x‖^2)^(3:ℝ) = ‖v x‖^6 := by norm_num; ring
    simp_rw [he]
    exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hb)
  simp only [one_mul] at h
  unfold μ at h
  rw [hv'] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (integral_nonneg fun _ => by positivity) h6 (by norm_num))
    (mul_nonneg volCost_pos.le (sq_nonneg r)))

end Counting
end CriticalFlow
