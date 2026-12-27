-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Interior

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Interior

open Real

/-- All four kernel bounds used below, with a common constant. -/
structure KernelControl (K : Kernel) (C : ℝ) : Prop where
  mass : ∀ τ : ℝ, 0 < τ → Integrable (K τ) ∧ ∫ z, |K τ z| ≤ C * τ^(-(1/2:ℝ))
  shift : ∀ τ : ℝ, 0 < τ → ∀ h : Space,
    ∫ z, |K τ (z+h) - K τ z| ≤ C * ‖h‖^(1/2:ℝ) * τ^(-(3/4:ℝ))
  diff : ∀ τ : ℝ, 0 < τ → ∀ i : Fin 3,
    Integrable (dx (K τ) i) ∧ (∫ z, dx (K τ) i z) = 0 ∧
    Integrable (fun z => ‖z‖^(1/2:ℝ) * |dx (K τ) i z|) ∧
    (∫ z, ‖z‖^(1/2:ℝ) * |dx (K τ) i z|) ≤ C * τ^(-(3/4:ℝ))

theorem common_kernel :
    ∃ C : ℝ, 0 < C ∧ ∀ a m l, KernelControl (oseenKernel a m l) C := by
  choose A ha hA using fun a m l => oseenKernel_L1_bound a m l
  choose B hb hB using fun a m l => oseenKernel_translate_L1_bound a m l
  choose D hd hD using fun a m l i => dx_oseenKernel_weighted_L1_bound a m l i
  let J : Fin 3 × Fin 3 × Fin 3 × Fin 3 → ℝ :=
    fun v => A v.1 v.2.1 v.2.2.1 + B v.1 v.2.1 v.2.2.1 + D v.1 v.2.1 v.2.2.1 v.2.2.2
  let C := ∑ v, J v
  have hj (v) : 0 < J v :=
    add_pos (add_pos (ha _ _ _) (hb _ _ _)) (hd _ _ _ _)
  have hC (a m l i : Fin 3) : A a m l + B a m l + D a m l i ≤ C :=
    Finset.single_le_sum (f := J) (fun j _ => (hj j).le) (Finset.mem_univ (a,m,l,i))
  refine ⟨C, Finset.sum_pos (fun j _ => hj j) Finset.univ_nonempty,?_⟩
  intro a m l
  constructor
  · intro τ ht
    exact ⟨integrable_oseenKernel ht a m l, (hA a m l ht).trans
      (mul_le_mul_of_nonneg_right (by linarith [hC a m l 0,hb a m l,hd a m l 0]) (by positivity))⟩
  · intro τ ht h
    have hbc : B a m l ≤ C := by linarith [hC a m l 0, ha a m l, hd a m l 0]
    exact (hB a m l ht h).trans (by gcongr)
  · intro τ ht i
    have hdc : D a m l i ≤ C := by linarith [hC a m l i,ha a m l,hb a m l]
    exact ⟨integrable_dx_oseenKernel ht a m l i, integral_dx_oseenKernel_eq_zero ht a m l i,
      integrable_rpow_half_dx_oseenKernel ht a m l i, (hD a m l i ht).trans (by gcongr)⟩

lemma convolution_integrable {k f : Space → ℝ} (hi : Integrable k) (hf : Continuous f)
    {B : ℝ} (hb : ∀ z, |f z| ≤ B) (x : Space) :
    Integrable (fun z => k z * f (x-z)) volume := by
  refine (hi.abs.mul_const B).mono'
    (hi.aestronglyMeasurable.mul (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem convolution_bound {k f : Space → ℝ} (hi : Integrable k)
    {B : ℝ} (hb : ∀ z, |f z| ≤ B) (x : Space) :
    |conv k f x| ≤ (∫ z, |k z|) * B := by
  rw [← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const B) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem convolution_difference {k f : Space → ℝ} (hi : Integrable k) (hf : Continuous f)
    {B : ℝ} (hb : ∀ z, |f z| ≤ B) (x y : Space) :
    |conv k f y - conv k f x| ≤ (∫ z, |k (z+(y-x)) - k z|) * B := by
  have hy : conv k f y = ∫ z, k (z+(y-x)) * f (x-z) := by
    unfold conv
    rw [← integral_add_right_eq_self (fun z => k z * f (y-z)) (y-x)]
    simp only [show ∀ z : Space, y-(z+(y-x)) = x-z from fun z => by abel]
  have hk := hi.comp_add_right (y-x)
  rw [hy,conv,← integral_sub (convolution_integrable hk hf hb x)
    (convolution_integrable hi hf hb x)]
  simp_rw [← sub_mul]
  exact convolution_bound (hk.sub hi) hb x

/-- Cancellation against the value at the observation point. -/
theorem convolution_cancel {k f : Space → ℝ} (hi : Integrable k) (hz : (∫ z, k z) = 0)
    (hw : Integrable (fun z => ‖z‖^(1/2:ℝ) * |k z|))
    (hf : Continuous f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    (hh : ∀ y z, |f y - f z| ≤ B * ‖y-z‖^(1/2:ℝ)) (x : Space) :
    |conv k f x| ≤ (∫ z, ‖z‖^(1/2:ℝ) * |k z|) * B := by
  have he : conv k f x = ∫ z, (k z * f (x-z) - k z * f x) := by
    rw [integral_sub (convolution_integrable hi hf hb x) (hi.mul_const _),
      integral_mul_const,hz,zero_mul,sub_zero]
    rfl
  rw [he,← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.mul_const B) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,← mul_sub,abs_mul]
  have h := hh (x-z) x
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

end Interior
end CriticalFlow
