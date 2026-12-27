-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Epoch.Assembly
public import CriticalFlow.Epoch.Unmarked

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Regular

open Real

def RegularCylinder (u : Velocity) (x : Space) (t r C α : ℝ) :=
  (∀ s ∈ Ioc (t-(r/2)^2) t, ∀ y ∈ ball x (r/2), ‖u s y‖ ≤ C/r) ∧
  ∀ d : ℝ, 0 < d → d ≤ r/4 → ∀ s ∈ Icc (t-d^2) t, ∀ y ∈ ball x d,
    ‖u s y - u t x‖ ≤ C*(d/r)^α/r

def Regularity (ε C α : ℝ) : Prop :=
  ∀ (u : Velocity) (p : Pressure) (J : Set ℝ), ClassicalFlow u p J →
    OrdConnected J → ∀ (x : Space) (t r : ℝ), 0 < r → Icc (t-r^2) t ⊆ J →
    ∀ h : ℝ → ℝ, ContDiffOn ℝ ∞ h (Icc (t-r^2) t) →
    localMass u (cylinder x t r) + pMass (Counting.gauge p h) (cylinder x t r) ≤ ε*r^2 →
    RegularCylinder u x t r C α

theorem regularity (js : JSHolder) (sc : ClassicalScaling) (mc : MomentScaling) :
    ∃ ε C α : ℝ, 0 < ε ∧ 0 < C ∧ 0 < α ∧ α ≤ 1 ∧ Regularity ε C α := by
  obtain ⟨ε,C,α,he,hc,ha,ha',H⟩ := js
  refine ⟨ε,C,α,he,hc,ha,ha',?_⟩
  intro u p J hu hJ x t r hr hsub h hh hm
  have hmap (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 0) : t+r^2*s ∈ Icc (t-r^2) t := by
    constructor <;> nlinarith [hs.1,hs.2,sq_pos_of_pos hr]
  have scaled := sc u p J (Icc (-1) 0) hu hJ ordConnected_Icc
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr (by norm_num))
    x t r hr (fun s hs => hsub (hmap s hs))
  have smooth_h : ContDiffOn ℝ ∞ (fun s => r^2 * h (t+r^2*s)) (Icc (-1:ℝ) 0) :=
    contDiffOn_const.mul (hh.comp (by fun_prop) hmap)
  have sol : Solution (rescale u x t r) (rescalePressure (Counting.gauge p h) x t r)
      univ (Icc (-1) 0) := by
    have heq : rescalePressure (Counting.gauge p h) x t r =
        fun s y => rescalePressure p x t r s y - r^2*h (t+r^2*s) := by
      funext s y; simp [rescalePressure,Counting.gauge,mul_sub]
    rw [heq]
    exact scaled.toSolution.pressure_shift smooth_h
  obtain ⟨h₁,h₂⟩ := H _ _ sol (by
    rw [(mc x t r hr).1,(mc x t r hr).2,← add_div,div_le_iff₀ (by positivity)]
    exact hm)
  constructor
  · intro s hs y hy
    obtain ⟨σ,hσ,z,hz,hs',hy'⟩ := Interior.scale_back hr hs hy
    have h := h₁ σ (by norm_num at hσ ⊢; exact hσ) z hz
    rw [rescale,norm_dilate _ _ hr,hs',hy',mul_comm] at h
    exact (le_div_iff₀ hr).mpr h
  intro d hd hd' s hs y hy
  have hd'' : d/r ≤ 1/4 := by rw [div_le_iff₀ hr]; linarith
  have hσ : (s-t)/r^2 ∈ Icc (-(d/r)^2) 0 := by
    refine ⟨?_,div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (sq_nonneg r)⟩
    rw [div_pow,← neg_div,div_le_div_iff_of_pos_right (by positivity)]
    linarith [hs.1]
  have hz : r⁻¹ • (y-x) ∈ ball (0:Space) (d/r) := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r⁻¹),
      ← dist_eq_norm,div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hy) (by positivity)
  have h := h₂ _ (by positivity) hd'' _ hσ _ hz
  simp only [rescale,dilate,show t+r^2*((s-t)/r^2)=s by field_simp; ring,
    smul_inv_smul₀ hr.ne',add_sub_cancel,mul_zero,add_zero,smul_zero,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr] at h
  exact (le_div_iff₀ hr).mpr (by rwa [mul_comm])

end Regular
end CriticalFlow
