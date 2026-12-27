-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Excess

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

open scoped Classical

/-- A lower bound on the cost in the 10/9 time power follows even
when the time interval is short. -/
lemma mark_cost {E : ℝ → ℝ} {s N : ℝ}
    (hs : -1 ≤ s) (hs' : s ≤ 0) (hn : 2 ≤ N)
    (he : ∀ t, 0 ≤ E t) (hi : IntegrableOn E (Ioo s 0))
    (hj : IntegrableOn (fun t => E t^(10/9:ℝ)) (Ioo s 0))
    (hm : 8/N ≤ ∫ t in Ioo s 0, E t) :
    (N^2)⁻¹ ≤ ∫ t in Ioo s 0, E t^(10/9:ℝ) := by
  have hp : 0 < N := by linarith
  have h (t : ℝ) : E t ≤ N⁻¹ + N * E t^(10/9:ℝ) := by
    rcases le_or_gt (E t) N⁻¹ with h|h
    · exact le_add_of_le_of_nonneg h (mul_nonneg hp.le (rpow_nonneg (he t) _))
    have ht := (inv_pos.mpr hp).trans h
    have h₁ : N⁻¹ ≤ E t^(1/9:ℝ) := by
      have h₂ : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h₃ := rpow_le_rpow_of_exponent_ge (inv_pos.mpr hp) h₂ (by norm_num : (1/9:ℝ) ≤ 1)
      rw [rpow_one] at h₃
      exact h₃.trans (rpow_le_rpow (inv_pos.mpr hp).le h.le (by norm_num))
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [show (10/9:ℝ) = 1/9+1 by norm_num,rpow_add_one ht.ne',← mul_assoc]
    exact le_mul_of_one_le_left ht.le ((inv_le_iff_one_le_mul₀ hp).mp h₁ |>.trans_eq (mul_comm _ _))
  have hc : IntegrableOn (fun _ : ℝ => N⁻¹) (Ioo s 0) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hb : (∫ t in Ioo s 0, E t) ≤ ∫ t in Ioo s 0, N⁻¹ + N * E t^(10/9:ℝ) :=
    integral_mono hi (hc.add (hj.const_mul N)) h
  rw [integral_add hc (hj.const_mul N),integral_const_mul,setIntegral_const,smul_eq_mul,
    Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith)] at hb
  have hsmall : (0-s)*N⁻¹ ≤ N⁻¹ :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have hl : N⁻¹ ≤ N*(∫ t in Ioo s 0, E t^(10/9:ℝ)) := by
    rw [div_eq_mul_inv] at hm
    linarith [inv_pos.mpr hp]
  rw [show (N^2)⁻¹ = N⁻¹/N by field_simp,div_le_iff₀ hp,mul_comm]
  exact hl

def Marked (u : Velocity) (s b N : ℝ) (D : Finset Site) :=
  ∀ k : Site, k ∈ D ↔ 8/N ≤ cost u s b k

theorem mark {u : Velocity} {s b N : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 0) (hn : 2 ≤ N)
    (h : CubeBudget u s b N) :
    ∃ D : Finset Site, Marked u s b N D ∧ (D.card : ℝ) ≤ N^3 := by
  let A := {k : Site | 8/N ≤ cost u s b k}
  have hp : 0 < N := by linarith
  have hb (F : Finset Site) (hf : ↑F ⊆ A) : (F.card:ℝ) ≤ N^3 := by
    have ht : (F.card:ℝ)*(N^2)⁻¹ ≤ N := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact (Finset.sum_le_sum (fun k hk => mark_cost hs hs' hn
        (fun _ => pow_nonneg lpNorm_nonneg _) (h.integrable k) (h.power k) (hf hk))).trans
        (h.total F)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at ht
    exact ht.trans_eq (by ring)
  have hfin : A.Finite := by
    by_contra h'
    obtain ⟨n,hn'⟩ := exists_nat_gt (N^3)
    obtain ⟨F,hF,hc⟩ := Set.Infinite.exists_subset_card_eq h' n
    have h' := hb F hF
    rw [hc] at h'
    exact hn'.not_ge h'
  exact ⟨hfin.toFinset,fun _ => hfin.mem_toFinset,hb _ (by simp)⟩

theorem sites_near {W : ℝ} (hw : Counting.RowBound W) (x : Space) :
    ∃ F : Finset Site, (F.card : ℝ) ≤ 625*W ∧
      (∀ j ∈ F, ∃ y ∈ unitCube j, dist x y < 2) ∧
      ball x 2 ⊆ ⋃ j ∈ F, unitCube j := by
  obtain ⟨k,hk⟩ := Counting.site_strict x
  let A := {j : Site | ∃ y ∈ unitCube j, dist x y < 2}
  have hnear {j : Site} (hj : j ∈ A) : dist (point k) (point j) ≤ 4 := by
    obtain ⟨y,hy,hy'⟩ := hj
    rw [dist_comm] at hk
    linarith [dist_triangle (point k) x y,dist_triangle (point k) y (point j),cube_radius hy]
  have hf := (Counting.finite_near k (by norm_num : (0:ℝ) ≤ 4)).subset
    (show A ⊆ _ from fun _ hj => hnear hj)
  refine ⟨hf.toFinset,?_,fun _ hj => hf.mem_toFinset.mp hj,?_⟩
  · convert Counting.card_near hw (by norm_num : (0:ℝ) ≤ 4) k hf.toFinset
      (fun _ hj => hnear (hf.mem_toFinset.mp hj)) using 1
    ring
  intro z hz
  have hm : z ∈ ⋃ j : Site, unitCube j := by rw [Counting.cube_partition.1]; trivial
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  rw [mem_ball,dist_comm] at hz
  exact mem_iUnion₂.mpr ⟨j,hf.mem_toFinset.mpr ⟨z,hj,hz⟩,hj⟩

end Regular
end CriticalFlow
