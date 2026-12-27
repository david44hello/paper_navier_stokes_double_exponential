-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.ShellCharge

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open Real
open scoped Classical

namespace Counting

@[simp] theorem point_zero : point 0 = 0 := by
  ext i
  simp [point]

def RowBound (W : ℝ) : Prop :=
  ∀ k : Site, ∀ F : Finset Site, ∑ j ∈ F, siteKernel k j ≤ W

theorem card_near {W r : ℝ} (hW : RowBound W) (hr : 0 ≤ r)
    (k : Site) (F : Finset Site) (hF : ∀ j ∈ F, dist (point k) (point j) ≤ r) :
    (F.card : ℝ) ≤ (1+r)^4 * W := by
  have h (j : Site) (hj : j ∈ F) : 1 ≤ (1+r)^4 * siteKernel k j := by
    rw [siteKernel,← div_eq_mul_inv,one_le_div (by positivity)]
    gcongr
    exact hF j hj
  calc
    _ = ∑ _j ∈ F, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ F, (1+r)^4 * siteKernel k j := Finset.sum_le_sum h
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hW k F) (by positivity)

theorem finite_near (k : Site) {r : ℝ} (hr : 0 ≤ r) :
    {j : Site | dist (point k) (point j) ≤ r}.Finite := by
  obtain ⟨W,_,hw⟩ := kernel_bound
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+r)^4 * W)
  obtain ⟨F,hF,hcard⟩ := Set.Infinite.exists_subset_card_eq h n
  have h' := card_near hw hr k F (fun _ hj => hF hj)
  rw [hcard] at h'
  exact hn.not_ge h'

theorem inner_sites {R : ℝ} (hr : 0 ≤ R) :
    ∃ F : Finset Site, F.Nonempty ∧ ∀ k : Site, k ∈ F ↔ ‖point k‖ ≤ R := by
  have h := finite_near 0 hr
  exact ⟨h.toFinset,⟨0,by simp [hr]⟩,fun k => by simp⟩

theorem site_strict (x : Space) : ∃ k : Site, dist x (point k) < 1 := by
  let k : Site := fun i => ⌊x i + 1/2⌋
  have h (i : Fin 3) : |x i - point k i| ≤ 1/2 := by
    simp only [point,Lattice.lat_apply,one_mul,k]
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (x i + 1/2), Int.lt_floor_add_one (x i + 1/2)]
  refine ⟨k,?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num : (0:ℝ)<1)]
  calc
    _ ≤ ∑ _i : Fin 3, (1/2 : ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      exact h i
    _ < _ := by norm_num

/-- A fixed finite cover of a double ball by unit balls. -/
theorem near_cover {W : ℝ} (hW : RowBound W) (k : Site) :
    ∃ F : Finset Site, (F.card : ℝ) ≤ 256*W ∧
      (∀ j ∈ F, dist (point k) (point j) ≤ 3) ∧
      ball (point k) 2 ⊆ ⋃ j ∈ F, ball (point j) 1 := by
  have h := finite_near k (by norm_num : (0:ℝ) ≤ 3)
  have hF (j : Site) (hj : j ∈ h.toFinset) : dist (point k) (point j) ≤ 3 :=
    h.mem_toFinset.mp hj
  refine ⟨h.toFinset,by convert card_near hW (by norm_num : (0:ℝ) ≤ 3) k _ hF using 1; ring,hF,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := site_strict x
  have hj' : j ∈ h.toFinset := h.mem_toFinset.mpr (show dist (point k) (point j) ≤ 3 by
    rw [mem_ball,dist_comm] at hx
    linarith [dist_triangle (point k) x (point j)])
  exact mem_iUnion₂.mpr ⟨j,hj',hj⟩

theorem multiplicity {W : ℝ} (hW : RowBound W) (F : Finset Site) (x : Space) :
    ((F.filter fun k => x ∈ ball (point k) 1).card : ℝ) ≤ 81*W := by
  obtain ⟨k,hk⟩ := site_strict x
  have h (j : Site) (hj : j ∈ F.filter fun i => x ∈ ball (point i) 1) :
      dist (point k) (point j) ≤ 2 := by
    have h' := mem_ball.mp (Finset.mem_filter.mp hj).2
    rw [dist_comm] at hk
    linarith [dist_triangle (point k) x (point j)]
  convert card_near hW (by norm_num : (0:ℝ) ≤ 2) k _ h using 1
  ring

theorem shell_point {g : Site → ℝ} {R ε W B : ℝ} (hg : ∀ j, 0 ≤ g j)
    (hB : ∀ j, g j ≤ B) (hW : RowBound W)
    (hs : ∀ l : Site, |‖point l‖-R| ≤ 10 → pressureSum g l ≤ ε)
    {j k : Site} (hk : ‖point k‖ ≤ R) (hjk : dist (point k) (point j) ≤ 3)
    (hj : R < ‖point j‖) : g j ≤ ε := by
  have ht : |‖point j‖-R| ≤ 10 := by
    have hu := abs_le.mp (abs_norm_sub_norm_le (point k) (point j))
    rw [← dist_eq_norm] at hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h := (kernel_sum hg hB hW j).sum_le_tsum {j}
    (fun l _ => mul_nonneg (kernel_pos j l).le (hg l))
  simpa [siteKernel] using h.trans (hs j ht)

end Counting
end CriticalFlow
