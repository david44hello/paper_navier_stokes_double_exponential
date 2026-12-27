-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch
public import CriticalFlow.Walk

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! # One-sided propagation geometry -/

theorem cube_radius {k : Site} {y : Space} (hy : y ∈ unitCube k) :
    dist y (point k) ≤ 1 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (1/2 : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      exact abs_le.mpr ⟨(hy i).1,(hy i).2.le⟩
    _ ≤ _ := by norm_num

theorem coord_bound (x y : Space) : |x 0 - y 0| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact PiLp.dist_apply_le x y 0

/-- A rectangular envelope of the closed box. -/
def envelope (α : ℝ) : Set Space :=
  {z | 1 ≤ z 0 ∧ z 0 ≤ 40000*α ∧ z 1 ^ 2 + z 2 ^ 2 ≤ (40000*α^2)^2}

theorem box_subset_envelope (α : ℝ) : closure (box α) ⊆ envelope α := by
  have hc : IsClosed (envelope α) := by
    unfold envelope
    simp only [ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const))
  apply closure_minimal _ hc
  intro z hz
  rcases hz with ⟨h₀,h₁,h₂⟩
  unfold q at h₁ h₂
  exact ⟨h₀.le, by linarith, by linarith⟩

theorem box_radius {z : Space} {α : ℝ} (ha : 1 ≤ α) (hz : z ∈ envelope α) :
    ‖z‖ ≤ 80000*α^2 := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.sum_univ_zero,
    add_zero, Real.norm_eq_abs, sq_abs]
  have h₀ : z 0 ≤ 40000*α^2 := by nlinarith [hz.2.1]
  have h₁ := pow_le_pow_left₀ (by linarith [hz.1] : 0 ≤ z 0) h₀ 2
  have h₂ := hz.2.2
  norm_num at *
  linarith [sq_nonneg (40000*α^2)]

def shifted (k z : Space) : Space := k + (40 : ℝ) • direction 0 + z

theorem shifted_first (k z : Space) : shifted k z 0 = k 0 + 40 + z 0 := by
  simp [shifted,direction,EuclideanSpace.single]

theorem shift_length (k z : Space) : dist k (shifted k z) ≤ 40 + ‖z‖ := by
  have he : ‖direction 0‖ = 1 := by simp [direction, EuclideanSpace.single]
  refine (dist_triangle k (k+(40 : ℝ) • direction 0) _).trans ?_
  simp [shifted,dist_eq_norm, norm_smul, he]

def obstructed (F : Finset Space) (α : ℝ) (k : Space) : Prop :=
  ∃ y ∈ F, ∃ z ∈ envelope α, dist (shifted k z) y < 21

/-- Starting near the origin, only linearly many moves are needed.
Even the last box and its unit neighborhood are polynomially close. -/
theorem regular_box (F : Finset Space) {α P : ℝ} (ha : 1 ≤ α) (hP : 1 ≤ P)
    (hf : (F.card : ℝ) ≤ P) {k₀ : Space} (hk₀ : k₀ ∈ F) (ho : ‖k₀‖ ≤ 12) :
    ∃ k ∈ F, ‖k‖ ≤ 100000*P*α^2 ∧ ¬ obstructed F α k ∧
      ∀ z ∈ closure (box α), ∀ y : Space, dist y (shifted k z) ≤ 1 →
        y ∈ annulus 0 1 (200000*P*α^2) := by
  have ha2 : 1 ≤ α^2 := by nlinarith
  have hp2 : α^2 ≤ P*α^2 := le_mul_of_one_le_left (sq_nonneg _) hP
  have advance : ∀ k ∈ F, obstructed F α k → ∃ y ∈ F, k 0 < y 0 ∧
      dist k y ≤ 90000*α^2 := by
    rintro k _ ⟨y,hy,z,hz,hd⟩
    refine ⟨y,hy,?_,?_⟩
    · have h := (abs_le.mp (coord_bound (shifted k z) y)).2
      rw [shifted_first] at h
      linarith [hz.1]
    · linarith [dist_triangle k (shifted k z) y,shift_length k z,box_radius ha hz]
  obtain ⟨k,hk,hclear,hfirst,hstep⟩ := last_site F (fun x => x 0) (obstructed F α)
    (by positivity) advance hk₀
  have hnorm : ‖k‖ ≤ 100000*P*α^2 := by
    have h := dist_triangle (0 : Space) k₀ k
    simp only [dist_zero_left] at h
    linarith [mul_le_mul_of_nonneg_right hf (sq_nonneg α)]
  refine ⟨k,hk,hnorm,hclear,?_⟩
  intro z hz y hy
  have hz' := box_subset_envelope α hz
  change 1 < dist y 0 ∧ dist y 0 < _
  rw [dist_zero_right]
  constructor
  · have h₀ := (abs_le.mp (coord_bound 0 k₀)).2
    have h₁ := (abs_le.mp (coord_bound (shifted k z) y)).2
    have h₂ := (abs_le.mp (coord_bound y 0)).2
    rw [shifted_first] at h₁
    simp only [PiLp.zero_apply,dist_zero_left,dist_zero_right] at h₀ h₂
    rw [dist_comm _ y] at h₁
    linarith [hz'.1]
  · have h := dist_triangle (0 : Space) k (shifted k z)
    have h' := dist_triangle (0 : Space) (shifted k z) y
    rw [dist_zero_left,dist_zero_left] at h h'
    rw [dist_comm _ y] at h'
    linarith [shift_length k z, box_radius ha hz']

end CriticalFlow
