-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.SiteCover

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Counting

open scoped Classical

lemma tube_measurable (k : Site) (r t : ℝ) : MeasurableSet (tube k r t) :=
  measurableSet_Ioo.prod measurableSet_ball

theorem moment_nn {E : Type} [NormedAddCommGroup E] (u : ℝ → Space → E)
    (p : ℝ) (S : Region) : 0 ≤ moment u p S :=
  integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _

def fRow (u : Velocity) (t : ℝ) (k : Site) := cubic u (tube k 1 t)

lemma cubic_nn (u : Velocity) (S : Region) : 0 ≤ cubic u S :=
  rpow_nonneg (moment_nn _ _ _) _

lemma gRow_nn (w : Velocity) (k : Site) : 0 ≤ gRow w k :=
  rpow_nonneg (moment_nn _ _ _) _

lemma gRow_pow (w : Velocity) (k : Site) :
    gRow w k ^ (5/3:ℝ) = moment w (10/3) (tube k 1 0) := by
  rw [gRow,← rpow_mul (moment_nn _ _ _)]
  norm_num

lemma cubic_pow (u : Velocity) (S : Region) : cubic u S ^ (3/2:ℝ) = moment u 3 S := by
  rw [cubic,← rpow_mul (moment_nn _ _ _)]
  norm_num

/-- Bounded overlap on the space-time slab, uniform over finite subfamilies. -/
theorem overlap_sum {W : ℝ} (hW : RowBound W) (F : Finset Site) (w : Velocity)
    (hi : IntegrableOn (density w (10/3)) (region univ 0)) :
    ∑ k ∈ F, (gRow w k)^(5/3:ℝ) ≤ 81*W * moment w (10/3) (region univ 0) := by
  let μ := volume.restrict (region univ 0)
  let d := density w (10/3)
  let D (j : Site) : Region := {z | z.2 ∈ ball (point j) 1}
  have hm (j : Site) : MeasurableSet (D j) := measurable_snd measurableSet_ball
  have hi' : Integrable d μ := hi
  have he (k : Site) : (gRow w k)^(5/3:ℝ) = ∫ z, (D k).indicator d z ∂μ := by
    rw [gRow_pow, integral_indicator (hm k)]
    unfold μ
    rw [Measure.restrict_restrict (hm k)]
    have hx : D k ∩ region univ 0 = tube k 1 0 := by
      ext z
      simp [D,region,tube,and_comm]
    rw [hx]
    rfl
  simp_rw [he]
  rw [← integral_finsetSum _ (fun k _ => hi'.indicator (hm k))]
  change _ ≤ 81*W * ∫ z, d z ∂μ
  rw [← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun k _ => hi'.indicator (hm k)))
    (hi'.const_mul _)
  intro z
  have hd : 0 ≤ d z := rpow_nonneg (norm_nonneg _) _
  calc
    _ = ∑ _j ∈ F.filter (fun k => z.2 ∈ ball (point k) 1), d z := by
      rw [Finset.sum_filter]
      simp [Set.indicator,D]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (multiplicity hW F z.2) hd

/-- An integral on the double ball is controlled by a finite sum of unit-ball integrals. -/
theorem integral_near {k : Site} {t : ℝ} {F : Finset Site}
    (hc : ball (point k) 2 ⊆ ⋃ j ∈ F, ball (point j) 1)
    {d : ℝ × Space → ℝ} (hd : ∀ z, 0 ≤ d z)
    (hi : ∀ (i : Site) (r : ℝ), IntegrableOn d (tube i r t)) :
    ∫ z in tube k 2 t, d z ≤ ∑ j ∈ F, ∫ z in tube j 1 t, d z := by
  have hm (i : Site) : Integrable ((tube i 1 t).indicator d) volume :=
    (hi i 1).integrable_indicator (tube_measurable _ _ _)
  have he (i : Site) : (∫ z in tube i 1 t, d z) =
      ∫ z, (tube i 1 t).indicator d z := (integral_indicator (tube_measurable _ _ _)).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hm i),← integral_indicator (tube_measurable _ _ _)]
  apply integral_mono ((hi k 2).integrable_indicator (tube_measurable _ _ _))
    (integrable_finsetSum _ (fun i _ => hm i))
  intro z
  have hp (j : Site) : 0 ≤ (tube j 1 t).indicator d z :=
    indicator_nonneg (fun _ _ => hd _) _
  by_cases hz : z ∈ tube k 2 t
  · obtain ⟨j,hj,hz'⟩ := mem_iUnion₂.mp (hc hz.2)
    have hzj : z ∈ tube j 1 t := ⟨hz.1,hz'⟩
    rw [indicator_of_mem hz]
    exact (indicator_of_mem hzj d).symm.le.trans
      (Finset.single_le_sum (f := fun i => (tube i 1 t).indicator d z) (fun i _ => hp i) hj)
  · rw [indicator_of_notMem hz]
    exact Finset.sum_nonneg fun i _ => hp i

end Counting
end CriticalFlow
