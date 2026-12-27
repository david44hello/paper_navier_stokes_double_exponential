-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Epoch.Source

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Regular

open Real

def field (u : Velocity) (b : ℝ) (z : ℝ × Space) := excess (u z.1) b z.2

def mass (u : Velocity) (s b : ℝ) (U : Set Space) :=
  ∫ z in slab s U, field u b z ^ 3

def cost (u : Velocity) (s b : ℝ) (k : Site) :=
  ∫ t in Ioo s 0, expense u k b t

structure CubeBudget (u : Velocity) (s b N : ℝ) : Prop where
  continuous : ContinuousOn (field u b) (slab s univ)
  integrable : ∀ k, IntegrableOn (expense u k b) (Ioo s 0)
  power : ∀ k, IntegrableOn (fun t => expense u k b t^(10/9:ℝ)) (Ioo s 0)
  integrableCube : ∀ k, IntegrableOn (fun z => field u b z^3) (slab s (unitCube k))
  mass_eq : ∀ k, mass u s b (unitCube k) = cost u s b k
  total : ∀ F : Finset Site, ∑ k ∈ F,
    (∫ t in Ioo s 0, expense u k b t^(10/9:ℝ)) ≤ N

lemma field_nn (u : Velocity) (b : ℝ) (z : ℝ × Space) : 0 ≤ field u b z :=
  le_max_right _ _

theorem excess_budget {u v p J a₀ M} (dec : Decomposition u v p J a₀ M)
    {s b N D : ℝ} (hd : 1 ≤ D) (hold : MixedHolder D)
    (hs : -1 ≤ s) (hs' : s ≤ 0) (hb : a₀ ≤ b)
    (hi : IntegrableOn (Counting.density (u-v) (10/3)) (slab (-1) univ))
    (htot : D*Counting.moment (u-v) (10/3) (slab (-1) univ) ≤ N) :
    CubeBudget u s b N := by
  have hJ : Ioo s 0 ⊆ Ioo (-1:ℝ) 0 := Ioo_subset_Ioo_left hs
  have hsub : slab s univ ⊆ slab (-1) univ := prod_mono hJ Subset.rfl
  have hc : ContinuousOn (field u b) (slab s univ) := by
    have h : ContinuousOn (Function.uncurry u) (slab s univ) :=
      dec.flow.velocity.continuousOn.mono (prod_mono (hJ.trans dec.on_open) Subset.rfl)
    unfold field excess
    exact (h.norm.sub continuousOn_const).sup continuousOn_const
  have hm : MeasurableSet (slab s univ) := measurableSet_Ioo.prod MeasurableSet.univ
  have hle (z : ℝ × Space) (hz : z ∈ slab s univ) :
      field u b z ^ (10/3:ℝ) ≤ Counting.density (u-v) (10/3) z := by
    have hv := (dec.mild.2.1 _ (Ioo_subset_Ioc_self (hJ hz.1)) z.2).trans hb
    apply rpow_le_rpow (field_nn _ _ _) _ (by norm_num)
    change max (‖u z.1 z.2‖ - b) 0 ≤ ‖u z.1 z.2 - v z.1 z.2‖
    exact max_le (by linarith [norm_sub_norm_le (u z.1 z.2) (v z.1 z.2)]) (norm_nonneg _)
  let f := fun z => field u b z ^ (10/3:ℝ)
  have hnn (z) : 0 ≤ f z := rpow_nonneg (field_nn _ _ _) _
  have hfi : IntegrableOn f (slab s univ) := by
    refine (hi.mono_set hsub).mono'
      ((hc.rpow_const (fun _ _ => Or.inr (by norm_num))).aestronglyMeasurable hm)
      (ae_restrict_of_forall_mem hm fun z hz => ?_)
    rw [Real.norm_of_nonneg (hnn z)]
    exact hle z hz
  have hcell (k : Site) := hold s hs hs' (point k) (unitCube k)
    (Counting.cube_measurable k) (Counting.cube_ball k) (field u b) hc (fun z _ => field_nn _ _ z)
    (hfi.mono_set (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨hc,fun k => (hcell k).1,fun k => (hcell k).2.1,fun k => (hcell k).2.2.1,
    fun k => (hcell k).2.2.2.1,?_⟩
  intro F
  let A (k : Site) := slab s (unitCube k)
  have ha (j : Site) : MeasurableSet (A j) := measurableSet_Ioo.prod (Counting.cube_measurable j)
  have ha' (j : Site) : A j ⊆ slab s univ := prod_mono Subset.rfl (subset_univ _)
  have hdisj : (↑F : Set Site).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun {z} h₁ h₂ =>
      disjoint_left.mp (Counting.cube_partition.2 hij) h₁.2 h₂.2
  calc
    _ ≤ ∑ j ∈ F, D*∫ z in A j, f z :=
      Finset.sum_le_sum fun j _ => (hcell j).2.2.2.2
    _ = D*∫ z in ⋃ j ∈ F, A j, f z := by
      rw [← Finset.mul_sum, integral_biUnion_finset F (fun j _ => ha j) hdisj
        (fun j _ => hfi.mono_set (ha' j))]
    _ ≤ D*Counting.moment (u-v) (10/3) (slab (-1) univ) := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hd)
      have hU : (⋃ j ∈ F, A j) ⊆ slab s univ :=
        iUnion₂_subset fun j _ => ha' j
      exact (setIntegral_mono_set hfi (Eventually.of_forall hnn) (Eventually.of_forall hU)).trans
        ((setIntegral_mono_on hfi (hi.mono_set hsub) hm hle).trans
          (setIntegral_mono_set hi (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)
            (Eventually.of_forall hsub)))
    _ ≤ _ := htot

theorem tenth_budget (sob : CriticalFlow.Sobolev3D) :
    ∃ L : ℝ, 0 < L ∧ ∀ {u v p J a₀ M}, Decomposition u v p J a₀ M → 2 ≤ M →
      IntegrableOn (Counting.density (u-v) (10/3)) (slab (-1) univ) ∧
      Counting.moment (u-v) (10/3) (slab (-1) univ) ≤ L*M^2 := by
  obtain ⟨C,hc,H⟩ := sob
  refine ⟨C^2,by positivity,?_⟩
  intro u v p J a₀ M d hm
  have hm' : 0 ≤ M := by linarith
  have hsm : smooth (u-v) univ (Ioo (-1) 0) :=
    (d.flow.velocity.mono (prod_mono d.on_open Subset.rfl)).sub
      (d.mild.1.mono (prod_mono Ioo_subset_Ioc_self Subset.rfl))
  have hg : (∫ s in Ioo (-1) 0, ∫ x, gradSq ((u-v) s) x) ≤ M := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
    exact d.dissipation_le
  obtain ⟨hi,he,h₂⟩ := spacetime_L10_3_le_of_energy_gradSq hc H hsm hm' hm' (by
    intro s hs
    have ht : s ∈ Ioc (-1:ℝ) 0 ∩ J := ⟨Ioo_subset_Ioc_self hs,d.on_open hs⟩
    exact ⟨d.remainder_mem ht,(d.energy_le ht).2⟩)
    (d.grad.mono_set (prod_mono Ioo_subset_Ioc_self Subset.rfl)) hg
  refine ⟨hi,(he.trans_le h₂).trans ?_⟩
  have h := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ M)
    (by norm_num : (2/3:ℝ) ≤ 1)
  rw [rpow_one] at h
  calc
    _ ≤ C^2*M*M := by gcongr
    _ = _ := by ring

end Regular
end CriticalFlow
