-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Green

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- A compact space-time support gives compact spatial support at every time. -/
theorem compact_slice {E : Type} [NormedAddCommGroup E] {v : ℝ → Space → E}
    (hv : HasCompactSupport (Function.uncurry v)) (t : ℝ) : HasCompactSupport (v t) := by
  have hc : IsCompact (tsupport (Function.uncurry v)) := hv
  have hk := hc.image (continuous_snd : Continuous (Prod.snd : ℝ × Space → Space))
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hk.isClosed
  intro x hx
  exact ⟨(t,x),subset_closure (show (t,x) ∈ Function.support (Function.uncurry v) from hx),rfl⟩

def dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Space → E) (t : ℝ) (x : Space) := deriv (fun s => f s x) t

theorem time_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Space → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    Function.uncurry (dt f) = fun z => fderiv ℝ (Function.uncurry f) z (1,0) := by
  funext ⟨t,x⟩
  have hd : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact ((hf.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t hd).deriv

theorem smooth_dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Space → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (dt f)) := by
  rw [time_direction hf]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem compact_dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Space → E} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hc : HasCompactSupport (Function.uncurry f)) :
    HasCompactSupport (Function.uncurry (dt f)) := by
  rw [time_direction hf]
  exact hc.fderiv_apply ℝ (1,0)

/-- Integrated time derivative, with no vanishing condition at either face. -/
theorem time_pair {f : Pressure} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hc : HasCompactSupport (Function.uncurry f)) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (∫ t in Icc t₁ t₂, ∫ x, dt f t x) = (∫ x, f t₂ x) - ∫ x, f t₁ x := by
  have hdt := smooth_dt hf
  have hd : Integrable (Function.uncurry (dt f)) ((volume.restrict (uIoc t₁ t₂)).prod volume) :=
    hdt.continuous.integrable_of_hasCompactSupport (compact_dt hf hc)
  have hi (t : ℝ) : Integrable (f t) volume :=
    (smooth_slice hf t).continuous.integrable_of_hasCompactSupport (compact_slice hc t)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    intervalIntegral_integral_swap hd,← integral_sub (hi t₂) (hi t₁)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact intervalIntegral.integral_deriv_eq_sub
    (fun s _ => (smooth_time hf x).differentiable (by simp) s)
    ((smooth_time hdt x).continuous.intervalIntegrable _ _)

end CriticalFlow
