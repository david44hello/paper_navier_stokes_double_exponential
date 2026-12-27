-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Earlier
public import CriticalFlow.Pressure.Correction

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- A change of pressure by a smooth function of time does not affect the
local equations. -/
theorem Solution.pressure_shift {u : Velocity} {p : Pressure} {Ω : Set Space} {I : Set ℝ}
    (hs : Solution u p Ω I) {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h I) :
    Solution u (fun s x => p s x - h s) Ω I where
  velocity := hs.velocity
  pressure := hs.pressure.sub (hh.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
  solenoidal := hs.solenoidal
  momentum := by
    intro s ht x hx
    have e : grad (fun y => p s y - h s) x = grad (p s) x := by
      ext i
      simp [grad,dx,fderiv_sub_const]
    rw [e]
    exact hs.momentum s ht x hx

theorem small_of_cylinder {u : Velocity} {p : Pressure} {Ω : Set Space} {I : Set ℝ}
    (ho : IsOpen Ω) (hi : IsOpen I) (hs : Solution u p Ω I)
    {x : Space} {t r ε : ℝ} (hr : 0 < r) (hB : closedBall x r ⊆ Ω)
    (hI : Icc (t-r^2) t ⊆ I)
    (hc : cylNorm (rescale u x t r) 3 + cylNorm (rescalePressure p x t r) (3/2) ≤ ε) :
    smallAt u x t r ε := by
  have h := PressureAnalysis.rescale_solution ho hi hs x t r
  have h₁ : closedBall (0:Space) 1 ⊆ {y | x + r • y ∈ Ω} := by
    intro y hy
    apply hB
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [mem_closedBall,dist_zero_right] at hy
    exact mul_le_of_le_one_right hr.le hy
  have h₂ : Icc (-1:ℝ) 0 ⊆ {s | t + r^2*s ∈ I} := by
    intro s hs'
    apply hI
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs'.1 (sq_nonneg r),
      mul_le_mul_of_nonneg_left hs'.2 (sq_nonneg r)]
  have h₃ := h.restrict h₁ h₂
  exact ⟨rescalePressure p x t r,h₃.restrict ball_subset_closedBall Subset.rfl,
    h₃.velocity,h₃.pressure,hc⟩

/-- In the proof of the counting estimate each chosen singular point
forces a large normalized test on some earlier cylinder, even allowing
a separate smooth pressure gauge for every earlier top. -/
theorem singular_lower_test (js : JiaSverak21) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u : Velocity) (p : Pressure),
      ClassicalFlow u p (Ico (-1) 0) → singular u univ (Ico (-1) 0) 0 0 →
      ∃ s ∈ Ioo (-1/2 : ℝ) 0, ∀ h : ℝ → ℝ, ContDiffOn ℝ ∞ h (Ioo (-1) 0) →
        ε < cylNorm (rescale u 0 s (1/2)) 3 +
          cylNorm (rescalePressure (fun t x => p t x - h t) 0 s (1/2)) (3/2) := by
  obtain ⟨ε,hε,H⟩ := earlier_failure js
  refine ⟨ε,hε,?_⟩
  intro u p hu hsing
  obtain ⟨s,hs,hfail⟩ := H u _ _ _ _ hsing (1/2) (by norm_num)
  have hs' : s ∈ Ioo (-1/2 : ℝ) 0 := ⟨by linarith [hs.2.1],hs.2.2⟩
  refine ⟨s,hs',?_⟩
  intro h hh
  by_contra! hle
  have sol := (hu.toSolution.restrict Subset.rfl Ioo_subset_Ico_self).pressure_shift hh
  apply hfail
  refine small_of_cylinder isOpen_univ isOpen_Ioo sol (by norm_num) (subset_univ _) ?_ hle
  intro t ht
  constructor <;> linarith [ht.1,ht.2,hs'.1,hs'.2]

end CriticalFlow
