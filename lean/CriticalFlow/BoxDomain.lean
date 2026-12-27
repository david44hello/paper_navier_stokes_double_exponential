-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.SlabExtended
public import CriticalFlow.Inputs.Extension

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Slab

private theorem segment_sq {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    (a*x+b*y)^2 ≤ a*x^2 + b*y^2 := by
  calc
    _ ≤ (a+b)*(a*x^2 + b*y^2) := by
      linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]
    _ = _ := by rw [h,one_mul]

theorem convex_box (α : ℝ) : Convex ℝ (box α) := by
  intro x hx y hy a b ha hb h
  have h₁ := (convex_Ioo (𝕜 := ℝ) 1 (4*α/q))
    (show x 0 ∈ Ioo 1 (4*α/q) from ⟨hx.1,hx.2.1⟩)
    (show y 0 ∈ Ioo 1 (4*α/q) from ⟨hy.1,hy.2.1⟩) ha hb h
  have h₂ := (convex_Iio (𝕜 := ℝ) ((4*α^2/q)^2)) hx.2.2 hy.2.2 ha hb h
  refine ⟨h₁.1,h₁.2,?_⟩
  change (a*x 1+b*y 1)^2 + (a*x 2+b*y 2)^2 < _
  change a*(x 1^2+x 2^2) + b*(y 1^2+y 2^2) < _ at h₂
  linarith only [h₂,segment_sq (x := x 1) (y := y 1) ha hb h,
    segment_sq (x := x 2) (y := y 2) ha hb h]

theorem box_extension {S a : ℝ} (hS : 0 < S) (ha : 1 ≤ a) (ext : SmoothExtension)
    {v : Velocity} (hv : smooth v (closure (box a)) (Icc 0 S)) :
    ∃ w : Velocity, ContDiff ℝ ∞ (Function.uncurry w) ∧ HasCompactSupport (Function.uncurry w) ∧
      ∀ t ∈ Icc 0 S, EqOn (w t) (v t) (closure (box a)) := by
  have hc : IsCompact (closure (box a)) :=
    (isBounded_ball.subset (box_in_ball ha)).isCompact_closure
  have hn : (interior (Icc (0:ℝ) S ×ˢ closure (box a))).Nonempty := by
    have ht : S/2 ∈ Ioo (0:ℝ) S := ⟨by linarith,by linarith⟩
    have hx : (2:ℝ) • direction 0 ∈ box a := by
      unfold box
      refine ⟨?_,?_,?_⟩ <;> norm_num [q,direction,EuclideanSpace.single]
      all_goals first | positivity | nlinarith [one_le_pow₀ ha (n := 4)]
    refine ⟨(S/2,(2:ℝ) • direction 0), mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset ((isOpen_Ioo.prod (open_box a)).mem_nhds
      (show (S/2,(2:ℝ) • direction 0) ∈ Ioo (0:ℝ) S ×ˢ box a from ⟨ht,hx⟩))
      (prod_mono Ioo_subset_Icc_self subset_closure)
  obtain ⟨F,hF,hK,hEq⟩ := ext _ (isCompact_Icc.prod hc)
    ((convex_Icc _ _).prod (convex_box a).closure) hn _ hv
  exact ⟨Function.curry F,hF,hK,fun t ht _ hx => hEq (show (t,_) ∈ _ from ⟨ht,hx⟩)⟩

end Slab
end CriticalFlow
