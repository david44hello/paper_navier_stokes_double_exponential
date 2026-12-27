-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Geometry
public import CriticalFlow.Discrete

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- Rounding to a nearest lattice site costs at most one in three dimensions. -/
theorem nearest_site (x : Space) : ∃ k : Site, dist x (point k) ≤ 1 := by
  let k : Site := fun i => ⌊x i + 1/2⌋
  refine ⟨k, cube_radius ?_⟩
  intro i
  simp only [point,Lattice.lat_apply,one_mul,k,mem_Ico]
  constructor <;> linarith [Int.floor_le (x i + 1/2),Int.lt_floor_add_one (x i + 1/2)]

private theorem radial_projection {x : Space} {R : ℝ} (hx : ‖x‖ ≤ R) :
    ∃ y : Space, ‖y‖ = R ∧ dist y x = R - ‖x‖ := by
  by_cases h : x = 0
  · obtain ⟨y,hy⟩ := exists_norm_eq Space ((norm_nonneg x).trans hx)
    exact ⟨y,hy,by simp [h,hy]⟩
  have hx' := norm_pos_iff.mpr h
  have hR : 1 ≤ R/‖x‖ := (one_le_div hx').mpr hx
  refine ⟨(R/‖x‖) • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    field_simp
  rw [dist_eq_norm,show (R/‖x‖) • x - x = (R/‖x‖-1) • x by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  field_simp

/-- Comparison of the exterior part of each interior kernel row with a
single row centered on the selected shell. -/
theorem radial_comparison {k : Site} {R : ℝ} (hk : ‖point k‖ ≤ R) :
    ∃ l : Site, |‖point l‖-R| ≤ 1 ∧
      ∀ j : Site, R < ‖point j‖ → siteKernel k j ≤ 16 * siteKernel l j := by
  obtain ⟨y,hy,hd⟩ := radial_projection hk
  obtain ⟨l,hl⟩ := nearest_site y
  have hnear : |‖point l‖-R| ≤ 1 := by
    rw [← hy, abs_sub_comm]
    exact (abs_norm_sub_norm_le y (point l)).trans (by rwa [← dist_eq_norm])
  refine ⟨l,hnear,?_⟩
  intro j hj
  have hdist : dist (point l) (point j) ≤ 1 + 2 * dist (point k) (point j) := by
    have h₁ := norm_sub_norm_le (point j) (point k)
    rw [← dist_eq_norm, dist_comm] at h₁
    rw [dist_comm y] at hl
    linarith [dist_triangle (point l) y (point j),dist_triangle y (point k) (point j)]
  have hle : (1+dist (point l) (point j))^4 ≤
      (2*(1+dist (point k) (point j)))^4 := by gcongr; linarith
  rw [mul_pow] at hle
  unfold siteKernel
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- There is a good shell within distance O(1 + H^p) if the p-moment of g
is bounded by H^p. -/
theorem good_shell {g : Site → ℝ} {p H ε W : ℝ} (hp : 1 ≤ p) (hH : 0 ≤ H)
    (he : 0 < ε) (hw : 0 < W) (hg : ∀ j, 0 ≤ g j)
    (hB : ∀ F : Finset Site, ∑ j ∈ F, (g j)^p ≤ H^p)
    (hW : ∀ k : Site, ∀ F : Finset Site, ∑ j ∈ F, siteKernel k j ≤ W) :
    ∃ R : ℝ, 20 ≤ R ∧ R ≤ 20 + 21 * ((W^(p-1) * (W*H^p)) / ε^p) ∧
      ∀ l, |‖point l‖-R| ≤ 10 → pressureSum g l ≤ ε := by
  have hc := pressure_budget hg hB hW hw hp
  obtain ⟨R,hr,hr',h⟩ := quiet_shell (fun k => ‖point k‖) (fun k => (pressureSum g k)^p)
    (Real.rpow_pos_of_pos he p) (by positivity) hc
  refine ⟨R,hr,hr',fun k hk => ?_⟩
  exact (Real.rpow_le_rpow_iff (tsum_nonneg fun j => mul_nonneg (kernel_pos k j).le (hg j))
    he.le (by linarith : 0 < p)).mp (h _ hk)

end CriticalFlow
