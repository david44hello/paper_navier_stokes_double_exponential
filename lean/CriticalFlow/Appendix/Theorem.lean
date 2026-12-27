-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Appendix.Induction
public import CriticalFlow.Bounds

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Interior

open Real

theorem partial_bound (H : InteriorInputs) {A : ℝ} (ha : 0 < A) (j : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : Velocity) (p : Pressure),
      Solution u p (ball 0 1) (Ioc (-1) 0) →
      (∀ s ∈ Ioc (-1:ℝ) 0, ∀ y ∈ ball (0:Space) 1, ‖u s y‖ ≤ A) →
      ∀ α : Index, α.length = j → ∀ s ∈ Ioc (-(1/2:ℝ)^2) 0,
      ∀ y ∈ ball (0:Space) (1/2), ‖pderivE α (u s) y‖ ≤ M := by
  obtain ⟨B,hb,h⟩ := unit_derivatives H ha j (1/2) (by norm_num) (by norm_num)
  refine ⟨3*B,by positivity,?_⟩
  intro u p hu hA α hα
  have hsub : times 1 ⊆ Ioc (-1:ℝ) 0 := by
    unfold times
    rw [one_pow]
    exact Ioo_subset_Ioc_self
  have hh := h u p (hu.restrict Subset.rfl hsub) (fun s hs => hA s (hsub hs))
  apply pderivE_le_Ioc_of_Ioo hu.velocity
  intro s hs y hy
  have hs' := times_mono (r := 1/2) (R := 1) (by norm_num) (by norm_num) hs
  have hc := smooth_slice_contDiffOn hu.velocity (hsub hs')
  have hy' := ball_subset_ball (by norm_num : (1/2:ℝ) ≤ 1) hy
  let v := pderivE α (u s) y
  calc
    _ = ‖∑ i : Fin 3, (v i) • direction i‖ := congrArg norm (space_eq_sum_direction v)
    _ ≤ ∑ i : Fin 3, ‖(v i) • direction i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,Real.norm_eq_abs,norm_direction,mul_one]
      unfold v
      rw [← pderivE_coord_apply_of_isOpen isOpen_ball hc α hy' i]
      exact (hh s hs i α hα.le y hy).1
    _ = _ := by simp

lemma scale_back {t r s : ℝ} {x y : Space}
    (hr : 0 < r) (hs : s ∈ Ioc (t-(r/2)^2) t) (hy : y ∈ ball x (r/2)) :
    ∃ σ ∈ Ioc (-(1/2:ℝ)^2) 0, ∃ z ∈ ball (0:Space) (1/2),
      t+r^2*σ = s ∧ x+r • z = y := by
  refine ⟨(s-t)/r^2,⟨?_,div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (sq_nonneg _)⟩,
    r⁻¹ • (y-x),?_,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith [hs.1]
  · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r⁻¹),
      inv_mul_lt_iff₀ hr,← dist_eq_norm]
    linarith [mem_ball.mp hy]
  · field_simp
    ring
  · rw [smul_inv_smul₀ hr.ne', add_sub_cancel]

/-- Lemma A.1 including the upper time face. No pressure norm is
assumed at any scale. -/
theorem interior_estimate (H : InteriorInputs) : InteriorEstimate := by
  intro A ha j
  obtain ⟨M,hm,h⟩ := partial_bound H ha j
  refine ⟨3^j*M,by positivity,?_⟩
  intro x t r hr u p hu hb s hs y hy
  let U := rescaleU u x t r
  have hc : ∀ σ ∈ Ioc (-1:ℝ) 0, ∀ z ∈ ball (0:Space) 1, ‖U σ z‖ ≤ A := by
    intro σ hσ z hz
    have hs' : t+r^2*σ ∈ Ioc (t-r^2) t :=
      ⟨by nlinarith [hσ.1,sq_pos_of_pos hr],by nlinarith [hσ.2,sq_pos_of_pos hr]⟩
    have hy' : x+r • z ∈ ball x r := by simpa using mem_ball_rescale x hr hz
    rw [show U σ z = r • u (t+r^2*σ) (x+r • z) from rfl,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm]
    exact (le_div_iff₀ hr).mp (hb _ hs' _ hy')
  have hscaled := h U _ (solution_rescale hr hu) hc
  obtain ⟨σ,hσ,z,hz,he,he'⟩ := scale_back hr hs hy
  have hσ' : σ ∈ Ioc (-1:ℝ) 0 := ⟨by linarith [hσ.1],hσ.2⟩
  have hz' := ball_subset_ball (by norm_num : (1/2:ℝ) ≤ 1) hz
  have hpar (α : Index) (hα : α.length = j) :
      ‖pderivE α (u s) y‖ ≤ M / r^(j+1) := by
    have h₁ := hscaled α hα σ hσ z hz
    unfold U at h₁
    rw [pderivE_rescaleU hr hu.velocity hσ' α hz',he,he',hα,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),mul_comm] at h₁
    exact (le_div_iff₀ (by positivity)).mpr h₁
  have hs' : s ∈ Ioc (t-r^2) t := ⟨by nlinarith [hs.1],hs.2⟩
  rw [mul_div_assoc]
  exact norm_iteratedFDeriv_le_of_pderivE_le isOpen_ball (smooth_slice_contDiffOn hu.velocity hs')
    (ball_subset_ball (half_le_self hr.le) hy) (by positivity) hpar

end Interior
end CriticalFlow
