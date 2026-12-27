-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Clip

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

theorem slice_expense (f : Flow c U P A R) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0) (k : Site) :
    expense (clipped f) k 0 t = cubeMass (clipped f t) (unitCube k) :=
  norm_cube ((clipped_cont f).comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,trivial⟩)) (clipped_mass f ht).1.integrableOn

theorem slice_sum (f : Flow c U P A R) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0)
    (F : Finset Site) :
    ∑ k ∈ F, expense (clipped f) k 0 t ≤ A^3 := by
  obtain ⟨hi,hh⟩ := clipped_mass f ht
  simp_rw [slice_expense f ht,cubeMass]
  have h : (↑F : Set Site).PairwiseDisjoint unitCube :=
    fun _ _ _ _ h => Counting.cube_partition.2 h
  rw [← integral_biUnion_finset F (fun k _ => Counting.cube_measurable k)
    h (fun _ _ => hi.integrableOn)]
  exact (setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall (subset_univ _))).trans hh

lemma slice_power {A e : ℝ} (ha : 2 ≤ A) (he : 0 ≤ e) (he' : e ≤ A^3) :
    e^(10/9:ℝ) ≤ A*e := by
  have hp : 0 < A := by linarith
  have hle : e^(1/9:ℝ) ≤ A := by
    refine (rpow_le_rpow he he' (by norm_num : (0:ℝ) ≤ 1/9)).trans ?_
    rw [← rpow_natCast A 3,← rpow_mul hp.le]
    exact (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ A)
      (by norm_num : (↑(3:ℕ):ℝ)*(1/9) ≤ 1)).trans_eq (rpow_one A)
  rw [show (10/9:ℝ) = 1/9+1 by norm_num,rpow_add_one' he (by norm_num : (1/9:ℝ)+1 ≠ 0)]
  exact mul_le_mul_of_nonneg_right hle he

theorem clipped_budget (f : Flow c U P A R) {s N : ℝ}
    (hs : -1 ≤ s) (hs' : s ≤ 0) (hN : A^4 ≤ N) :
    CubeBudget (clipped f) s 0 N := by
  let u := clipped f
  have ha := f.data.hA
  have ha' : 0 < A := by linarith
  have htime : Ioo s 0 ⊆ Icc (-1:ℝ) 0 :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs)
  have hcont : ContinuousOn (field u 0) (Icc (-1) 0 ×ˢ univ) := by
    exact ((clipped_cont f).norm.sub continuousOn_const).sup continuousOn_const
  have he (z : ℝ × Space) : field u 0 z = ‖u z.1 z.2‖ := by simp [field,excess]
  let d (z : ℝ × Space) := ‖u z.1 z.2‖^3
  have hi (k : Site) : IntegrableOn d (slab s (unitCube k)) := by
    have hc : ContinuousOn d (Icc (-1:ℝ) 0 ×ˢ closedBall (point k) 1) :=
      ((clipped_cont f).norm.pow 3).mono (prod_mono Subset.rfl (subset_univ _))
    exact (hc.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono htime ((Counting.cube_ball _).trans ball_subset_closedBall))
  have hprod (k : Site) : Integrable d
      ((volume.restrict (Ioo s 0)).prod (volume.restrict (unitCube k))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod ℝ Space]
    exact hi k
  have hint (k : Site) : IntegrableOn (expense u k 0) (Ioo s 0) := by
    exact (hprod k).integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => (slice_expense f (htime ht) k).symm)
  have hle (t : ℝ) (ht : t ∈ Ioo s 0) (k : Site) :
      expense u k 0 t ^ (10/9:ℝ) ≤ A * expense u k 0 t :=
    slice_power ha (pow_nonneg lpNorm_nonneg _) (by simpa [u] using slice_sum f (htime ht) {k})
  have hpow (k : Site) : IntegrableOn (fun t => expense u k 0 t^(10/9:ℝ)) (Ioo s 0) := by
    have hm : AEStronglyMeasurable (fun t => expense u k 0 t^(10/9:ℝ))
        (volume.restrict (Ioo s 0)) :=
      ((hint k).aemeasurable.pow_const (10/9:ℝ)).aestronglyMeasurable
    apply ((hint k).const_mul A).mono' hm
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
    have hp : 0 ≤ expense u k 0 t := pow_nonneg lpNorm_nonneg 3
    rw [Real.norm_of_nonneg (rpow_nonneg hp _)]
    exact hle t ht k
  change CubeBudget u s 0 N
  refine ⟨hcont.mono (prod_mono htime Subset.rfl),hint,hpow,?_,?_,?_⟩
  · intro k; simp_rw [he]; exact hi k
  · intro k
    unfold mass cost
    simp_rw [he]
    change (∫ z in slab s (unitCube k), d z) = _
    rw [slab,Measure.volume_eq_prod,← Measure.prod_restrict, integral_prod d (hprod k)]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => (slice_expense f (htime ht) k).symm
  intro F
  rw [← integral_finsetSum F (fun k _ => hpow k)]
  have hc : IntegrableOn (fun _ : ℝ => A^4) (Ioo s 0) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  apply le_trans (b := ∫ _t in Ioo s 0, A^4)
  · refine setIntegral_mono_on (integrable_finsetSum F (fun k _ => hpow k)) hc measurableSet_Ioo ?_
    intro t ht
    refine (Finset.sum_le_sum fun k _ => hle t ht k).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (slice_sum f (htime ht) F) ha'.le).trans_eq (by ring)
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith)]
  exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans hN

end Inside
end CriticalFlow
