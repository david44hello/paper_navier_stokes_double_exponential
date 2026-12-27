-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Weighted

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Slab

def plateau (a : ℝ) : Set Space :=
  {x | 2 ≤ x 0 ∧ x 0 ≤ 30000*a ∧ x 1^2 + x 2^2 ≤ (20000*a^2)^2}

theorem open_box (a : ℝ) : IsOpen (box a) := by
  unfold box
  simp only [ofPred_and]
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))

theorem box_in_ball {a : ℝ} (ha : 1 ≤ a) :
    box a ⊆ ball (0 : Space) (100000*a^2) := by
  intro x hx
  rw [mem_ball, dist_zero_right]
  nlinarith [box_radius ha (box_subset_envelope a (subset_closure hx))]

theorem buffer {a : ℝ} (ha : 1 ≤ a) {x : Space} (hx : x ∈ plateau a) :
    ball x (1/2) ⊆ box a := by
  intro y hy
  have hdist (i : Fin 3) : |y i - x i| < 1/2 := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le y x i).trans_lt hy
  rcases hx with ⟨hl,hr,hu⟩
  have h0 := abs_lt.mp (hdist 0)
  have hc (i : Fin 3) : y i ^ 2 ≤ 2*x i ^ 2 + 1 := by
    have h1 := abs_lt.mp (hdist i)
    nlinarith [sq_nonneg (y i - 2*x i)]
  have ha4 : 1 ≤ a^4 := by exact one_le_pow₀ ha
  unfold box q
  refine ⟨by linarith,by linarith,?_⟩
  linarith only [hu,hc 1,hc 2,ha4]

theorem face_weight {S a t : ℝ} {x : Space} (ha : 100 ≤ a) (hS : S ≤ 1)
    (ht : t ∈ Icc 0 S) (hx : x ∈ envelope a) (h : x ∉ plateau a) :
    g S a t x ≤ 4*a := by
  have hp : 0 ≤ S-t := sub_nonneg.mpr ht.2
  have hl : S-t ≤ 1 := by linarith [ht.1]
  have h₁ : 0 ≤ Slab.h S t := by unfold Slab.h; positivity
  have h₂ : Slab.h S t ≤ 2 := by unfold Slab.h; nlinarith
  obtain ⟨left,right,side⟩ := slab_faces ha hx.1
    (show 0 ≤ x 1^2+x 2^2 by positivity) h₁ h₂
  unfold g q
  rw [div_mul_eq_mul_div (1/10000 : ℝ) (a^2)]
  simp only [plateau,mem_ofPred_eq,not_and] at h
  rcases le_total (x 0) 2 with hleft|hleft
  · exact left hleft
  rcases le_total (30000*a) (x 0) with hright|hright
  · exact (right (by linarith)).trans (by linarith)
  have hy := lt_of_not_ge (h hleft hright)
  exact (side (by linarith)).trans (by linarith)

theorem near_weight {a S m d t : ℝ} {x : Space} (ha : 100 ≤ a)
    (hS : S ≤ 1) (ht : t ∈ Icc 0 (S-m)) (hm : 0 < m)
    (hd : 4 ≤ d) (hmd : 20 ≤ m*d) (hda : d ≤ m*a/4)
    (hx : x ∈ ball (d • direction 0) 1) :
    x ∈ plateau a ∧ a*m*d/2 ≤ g S a t x := by
  have hz : |x 0 - d| < 1 := by
    have hh := (PiLp.dist_apply_le x (d • direction 0) 0).trans_lt (mem_ball.mp hx)
    simpa [direction,EuclideanSpace.single,Real.dist_eq] using hh
  have hr : x 1^2 + x 2^2 ≤ 1 := by
    rw [mem_ball,dist_eq_norm,EuclideanSpace.norm_eq,Real.sqrt_lt' (by norm_num)] at hx
    norm_num [Fin.sum_univ_succ,direction,EuclideanSpace.single,PiLp.single_apply] at hx
    nlinarith [sq_nonneg (x 0 - d)]
  have ht' : m ≤ 1 := by linarith [ht.1,ht.2]
  have hh : m ≤ h S t := by unfold h; nlinarith [ht.2]
  have h1 := abs_lt.mp hz
  constructor
  · refine ⟨by linarith,?_,?_⟩
    · nlinarith
    · nlinarith [one_le_pow₀ (by linarith : 1 ≤ a) (n := 4)]
  · have hb := slab_near ha hd hm hmd hda (by linarith : d-1 ≤ x 0)
      (by linarith) hr hh
    unfold g q
    convert hb using 1
    ring

end Slab
end CriticalFlow
