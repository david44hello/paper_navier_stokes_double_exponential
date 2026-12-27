-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.BallIntegrals

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open Real

namespace Counting

theorem cube_measurable (j : Site) : MeasurableSet (unitCube j) := by
  have he : unitCube j = ⋂ i, (fun x : Space => x i - point j i) ⁻¹'
      Ico (-(1/2 : ℝ)) (1/2) := by
    ext x
    simp [unitCube]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (by fun_prop : Measurable fun x : Space => x i - point j i) measurableSet_Ico

theorem cube_ball (j : Site) : unitCube j ⊆ ball (point j) 1 := by
  intro x hx
  have h (i : Fin 3) : |x i - point j i| ≤ 1/2 := abs_le.mpr ⟨(hx i).1,(hx i).2.le⟩
  rw [mem_ball,dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num : (0:ℝ)<1)]
  calc
    _ ≤ ∑ _i : Fin 3, (1/2 : ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      exact h i
    _ < _ := by norm_num

theorem cube_characterization (j : Site) (x : Space) :
    x ∈ unitCube j ↔ j = fun i => ⌊x i + 1/2⌋ := by
  constructor
  · intro h
    funext i
    have h' := h i
    simp only [point,Lattice.lat_apply,one_mul,mem_Ico] at h'
    exact (Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩).symm
  · rintro rfl i
    simp only [point,Lattice.lat_apply,one_mul,mem_Ico]
    constructor <;> linarith [Int.floor_le (x i + 1/2),Int.lt_floor_add_one (x i + 1/2)]

theorem cube_partition : (⋃ j : Site, unitCube j) = univ ∧ Pairwise (Function.onFun Disjoint unitCube) := by
  constructor
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,(cube_characterization _ x).mpr rfl⟩
  · intro i j hij
    exact disjoint_left.mpr fun {x} hi hj => hij
      (((cube_characterization i x).mp hi).trans ((cube_characterization j x).mp hj).symm)

theorem short_weight {k j : Site} (h : dist (point k) (point j) ≤ 6) :
    1 ≤ 2401 * siteKernel k j := by
  rw [siteKernel, ← div_eq_mul_inv,one_le_div (by positivity)]
  calc
    _ ≤ (1+(6:ℝ))^4 := by gcongr
    _ = _ := by norm_num

theorem far_separation {k j : Site} (h : 6 < dist (point k) (point j))
    {z : Space} (hz : z ∈ unitCube j) :
    4 < dist (point k) z ∧ (dist (point k) z ^ 4)⁻¹ ≤ 16 * siteKernel k j := by
  have h₁ := cube_radius hz
  have h₂ := dist_triangle (point k) z (point j)
  have h₃ : 4 < dist (point k) z := by linarith
  refine ⟨h₃,?_⟩
  rw [siteKernel, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  calc
    _ ≤ (2*dist (point k) z)^4 := by gcongr; linarith
    _ = _ := by ring

end Counting
end CriticalFlow
