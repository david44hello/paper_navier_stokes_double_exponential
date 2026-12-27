-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.ChargeScale

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

theorem zero_drift {v : Velocity} {p : Pressure}
    (h : Solution v p (ball 0 1) (Icc (-1) 0)) :
    driftEquation v (fun _ _ => 0) p := by
  intro t ht x hx
  have he := h.momentum t (by rwa [interior_Icc]) x hx
  refine ⟨by simp [divV,dx],h.solenoidal _ (Ioo_subset_Icc_self ht) x hx,?_⟩
  simp
  rw [← sub_eq_zero] at he
  convert he using 1
  abel

theorem zero_drift_bound (js : JiaSverak21) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (v : Velocity) (p : Pressure),
    Solution v p (ball 0 1) (Icc (-1) 0) →
    smooth v (closedBall 0 1) (Icc (-1) 0) → smooth p (closedBall 0 1) (Icc (-1) 0) →
    cylNorm v 3 + cylNorm p (3/2) ≤ ε →
    ∀ x ∈ ball (0 : Space) (1/2), ‖v 0 x‖ ≤ C := by
  obtain ⟨ε,C,hε,hC,H⟩ := js
  refine ⟨ε,C,hε,hC,?_⟩
  intro v p hs hv hp he
  have hz : cylNorm (fun _ _ => (0 : Space)) 6 = 0 := by
    change (eLpNorm (0 : ℝ × Space → Space) 6 (cylMeasure 1)).toReal = 0
    simp
  exact H v (fun _ _ => 0) p hv contDiffOn_const hp (zero_drift hs)
    (by rwa [hz,add_zero]) 0 (by norm_num)

/-- Small data on earlier cylinders. The pressure is free to be
renormalized by a function of time on each cylinder. -/
def smallAt (u : Velocity) (x : Space) (t r ε : ℝ) : Prop :=
  ∃ p : Pressure, Solution (rescale u x t r) p (ball 0 1) (Icc (-1) 0) ∧
    smooth (rescale u x t r) (closedBall 0 1) (Icc (-1) 0) ∧
    smooth p (closedBall 0 1) (Icc (-1) 0) ∧
    cylNorm (rescale u x t r) 3 + cylNorm p (3/2) ≤ ε

/-- A singular point forces a failure of the unit small-data criterion
on some earlier cylinder of each prescribed radius. No smoothness at T
is required. -/
theorem earlier_failure (js : JiaSverak21) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u : Velocity) (Ω : Set Space) (I : Set ℝ) (T : ℝ) (x : Space),
    singular u Ω I T x → ∀ r : ℝ, 0 < r →
      ∃ s ∈ I ∩ Ioo (T-(r/2)^2) T, ¬ smallAt u x s r ε := by
  obtain ⟨ε,C,hε,hC,H⟩ := zero_drift_bound js
  refine ⟨ε,hε,?_⟩
  intro u Ω I T x hs r hr
  obtain ⟨s,hs',y,hy,hlarge⟩ := hs.2 (r/2) (by positivity) (C/r)
  refine ⟨s,hs',?_⟩
  rintro ⟨p,hsol,hu,hp,hn⟩
  let z := r⁻¹ • (y-x)
  have hz : z ∈ ball (0 : Space) (1/2) := by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,← dist_eq_norm]
    linarith [mem_ball.mp hy.2]
  have hv := H _ p hsol hu hp hn z hz
  have he : x + r • z = y := by unfold z; rw [smul_inv_smul₀ hr.ne']; abel
  rw [rescale,norm_dilate _ _ hr,he,mul_zero,add_zero] at hv
  exact (not_lt_of_ge hv) ((div_lt_iff₀' hr).mp hlarge)

end CriticalFlow
