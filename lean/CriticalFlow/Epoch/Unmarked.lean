-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Marks

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

def hitCost (W N : ℝ) := 625*W*(8/N)

/-- Excess restricted to any subregion of the two-ball and to times
after the marking time. -/
theorem unmarked_integral {W : ℝ} (hW : Counting.RowBound W)
    {u : Velocity} {s b N : ℝ} (hn : 2 ≤ N) (h : CubeBudget u s b N)
    {D : Finset Site} (hd : Marked u s b N D) {x : Space}
    (hx : ∀ j ∈ D, ∀ y ∈ unitCube j, 10 ≤ dist x y)
    {S : Set (ℝ × Space)} (hsub : S ⊆ slab s (ball x 2)) :
    IntegrableOn (fun z => field u b z^3) S ∧
    (∫ z in S, field u b z^3) ≤ hitCost W N := by
  classical
  obtain ⟨F,hF,hnear,hcov⟩ := sites_near hW x
  let A (j : Site) := slab s (unitCube j)
  let f (z : ℝ × Space) := field u b z ^ 3
  have hi (j : Site) : IntegrableOn f (A j) := h.integrableCube j
  have hm (j : Site) : MeasurableSet (A j) := measurableSet_Ioo.prod (Counting.cube_measurable j)
  have hdisj : (↑F : Set Site).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun {z} h₁ h₂ =>
      disjoint_left.mp (Counting.cube_partition.2 hij) h₁.2 h₂.2
  have hs : S ⊆ ⋃ j ∈ F, A j := by
    intro z hz
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (hcov (hsub hz).2)
    exact mem_iUnion₂.mpr ⟨j,hj,⟨(hsub hz).1,hj'⟩⟩
  have hv : IntegrableOn f (⋃ j ∈ F, A j) :=
    integrableOn_finset_iUnion.mpr (fun j _ => hi j)
  have hcost (j : Site) (hj : j ∈ F) : ∫ z in A j, f z ≤ 8/N := by
    change mass u s b (unitCube j) ≤ _
    rw [h.mass_eq]
    by_contra! hbad
    obtain ⟨y,hy,hy'⟩ := hnear j hj
    linarith [hx j ((hd j).mpr hbad.le) y hy]
  refine ⟨hv.mono_set hs,?_⟩
  calc
    _ ≤ ∫ z in ⋃ j ∈ F, A j, f z :=
      setIntegral_mono_set hv (Eventually.of_forall fun _ => pow_nonneg (field_nn _ _ _) 3)
        (Eventually.of_forall hs)
    _ = ∑ j ∈ F, ∫ z in A j, f z :=
      integral_biUnion_finset F (fun j _ => hm j) hdisj (fun j _ => hi j)
    _ ≤ ∑ _j ∈ F, 8/N := Finset.sum_le_sum hcost
    _ ≤ _ := by
      have hp : 0 < N := by linarith
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hF (by positivity)

/-- Counting and the source part for the very same set of cubes. -/
theorem budget_single {u : Velocity} {s b N : ℝ} (h : CubeBudget u s b N) (k : Site) :
    (∫ t in Ioo s 0, expense u k b t^(10/9:ℝ)) ≤ N := by
  simpa using h.total {k}

end Regular
end CriticalFlow
