-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.SlabIntegral

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Slab

def density (w : Velocity) (φ : Pressure) (t : ℝ) (x : Space) : ℝ :=
  (gradSq (w t) x + (intensity φ t x / 2 + 4*q)*‖w t x‖^2) * exp (φ t x)

theorem flux_integral {w : Velocity} {φ : Pressure}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hg : ContDiff ℝ ∞ (Function.uncurry φ))
    (hc : HasCompactSupport (Function.uncurry w)) (t : ℝ) :
    Integrable (density w φ t) volume ∧ flux w φ t = ∫ x, density w φ t x := by
  let f := fun x => (gradSq (w t) x + intensity φ t x / 2 * ‖w t x‖^2) * exp (φ t x)
  have h₁ : Continuous (gradSq (w t)) :=
    continuous_finsetSum _ (fun i _ => (smooth_dx (smooth_slice hw t) i).continuous.norm.pow 2)
  have hf : Continuous f :=
    (h₁.add (((smooth_slice (smooth_intensity hg) t).continuous.div_const 2).mul
      ((smooth_slice hw t).continuous.norm.pow 2))).mul (smooth_slice hg t).exp.continuous
  have hft := compact_slice hc t
  have hf' : HasCompactSupport f := by
    rw [hasCompactSupport_iff_eventuallyEq]
    have hdx (i : Fin 3) := hasCompactSupport_iff_eventuallyEq.mp (compact_dx hft i)
    filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hft,eventually_all.mpr hdx] with x hx hd
    simp [f,gradSq,hx,hd]
  have hi := hf.integrable_of_hasCompactSupport (μ := volume) hf'
  have hj : Integrable (weightedSq w φ t) volume :=
    (smooth_slice (smooth_weightedSq hw hg) t).continuous.integrable_of_hasCompactSupport
      (compact_slice (compact_weightedSq φ hc) t)
  have he : density w φ t = fun x => f x + 4*q * weightedSq w φ t x := by
    funext x
    unfold density f weightedSq
    ring
  rw [he]
  refine ⟨?_,?_⟩
  · simpa only [Pi.add_def] using hi.add (hj.const_mul (4*q))
  rw [integral_add hi (hj.const_mul _),integral_const_mul]
  rfl

variable {v : Velocity} {S P a b C : ℝ} {χ : Space → ℝ}

theorem flux_on_box (hχ : Cutoff (box a) χ C) (hv : Extended v S P a b) (t : ℝ) :
    IntegrableOn (density (truncateSpace χ v) (g S a) t) (box a) volume ∧
    flux (truncateSpace χ v) (g S a) t =
      ∫ x in box a, density (truncateSpace χ v) (g S a) t x := by
  obtain ⟨hi,hf⟩ := flux_integral (trunc_smooth hχ hv) (smooth_g S a) (trunc_compact χ hv) t
  refine ⟨hi.integrableOn, hf.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm⟩
  intro x hx
  obtain ⟨hw,hg,_⟩ := off_box hχ hx v t
  simp [density,hw,hg]

theorem final_sign {a : ℝ} (ha : 100 ≤ a) (S : ℝ) {x : Space} (hx : x ∈ box a) :
    g S a S x ≤ 0 ∧ intensity (g S a) S x ≤ 0 := by
  have h₀ : 1 < x 0 := hx.1
  have h₁ : 0 ≤ q := by unfold q; norm_num
  have h₂ : q / a^2 ≤ q := div_le_self h₁ (by nlinarith)
  have h₃ : 0 ≤ 4*(q/a^2)^2*(x 1^2+x 2^2) := by positivity
  constructor
  · simp only [g,h,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,mul_zero,zero_mul]
    have : 0 ≤ q/a^2*(x 1^2+x 2^2) := by positivity
    linarith [mul_nonneg h₁ (sq_nonneg (x 0))]
  · rw [formula]
    have : rate S S = 1 := by simp [rate]
    simp only [this]
    have h₄ := sq_nonneg (a*h S S - 2*q*x 0)
    unfold q at *
    nlinarith

theorem final_flux (hχ : Cutoff (box a) χ C) (hv : Extended v S P a b)
    (ha : 100 ≤ a) (hC : 1 ≤ C) (hs : 0 ≤ S) :
    flux (truncateSpace χ v) (g S a) S ≤ volume.real (box a) * (13*C^2*P^2) := by
  obtain ⟨hi,hf⟩ := flux_on_box hχ hv S
  have ha' : 1 ≤ a := by linarith
  rw [hf,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on hi (integrableOn_const (hs := box_finite ha')) (box_measurable a)
  intro x hx
  have ht : S ∈ Icc 0 S := ⟨hs,le_rfl⟩
  obtain ⟨hg,hF⟩ := final_sign ha S hx
  have hgrad := trunc_grad hχ hv hC ht hx
  have hw : ‖truncateSpace χ v S x‖ ≤ P :=
    (trunc_le hχ v S x).trans ((le_add_of_nonneg_right (sqrt_nonneg _)).trans (hv.size S ht x hx))
  have hm := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hle : P^2 ≤ C^2*P^2 := le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  unfold density
  calc
    _ ≤ (13*C^2*P^2)*exp (g S a S x) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      unfold q
      linarith [mul_nonpos_of_nonpos_of_nonneg hF (sq_nonneg ‖truncateSpace χ v S x‖),
        sq_nonneg P]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr hg)

theorem initial_weight {a S : ℝ} (ha : 100 ≤ a) (hs : 0 ≤ S) (hS : S ≤ 1)
    {x : Space} (hx : x ∈ box a) :
    g S a 0 x ≤ 10000*a^2 ∧ -130000*a^2 ≤ intensity (g S a) 0 x / 2 + 4*q := by
  have hz := box_subset_envelope a (subset_closure hx)
  have h0 := hz.1
  have h1 := hz.2.1
  have hw := (weight_bounds ha hS (show (0 : ℝ) ∈ Icc 0 S from ⟨le_rfl,hs⟩) hz).2.1
  have h' : h S 0 ≤ 2 := by unfold h; nlinarith
  constructor
  · have h₁ : 0 ≤ q/a^2*(x 1^2+x 2^2) := by unfold q; positivity
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h'
      (by linarith : 0 ≤ a)) (by linarith : 0 ≤ x 0)
    unfold g q
    unfold q at h₁
    linarith only [h₁,h₂,sq_nonneg (x 0 - 10000*a)]
  · have h₂ := (abs_le.mp hw).1
    unfold W at h₂
    unfold q
    linarith only [h₂,mul_le_mul_of_nonneg_left h' (sq_nonneg a),
      mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ a),sq_nonneg a]

theorem initial_flux (hχ : Cutoff (box a) χ C) (hv : Extended v S P a b)
    (ha : 100 ≤ a) (hs : 0 ≤ S) (hS : S ≤ 1) :
    -(130000 * exp (10001*a^2) * energy (v 0) (box a)) ≤
    flux (truncateSpace χ v) (g S a) 0 := by
  obtain ⟨hi,hf⟩ := flux_on_box hχ hv 0
  have hc : Integrable (fun x => ‖v 0 x‖^2) volume :=
    ((smooth_slice hv.sm 0).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (compact_sq (compact_slice hv.compact 0))
  rw [hf,← neg_mul,energy,← integral_const_mul]
  apply setIntegral_mono_on (hc.integrableOn.const_mul _) hi (box_measurable a)
  intro x hx
  obtain ⟨hg,hF⟩ := initial_weight ha hs hS hx
  have htr := pow_le_pow_left₀ (norm_nonneg _) (trunc_le hχ v 0 x) 2
  have h₁ : a^2 * exp (g S a 0 x) ≤ exp (10001*a^2) := by
    calc
      _ ≤ exp (a^2) * exp (10000*a^2) :=
        mul_le_mul (by linarith [add_one_le_exp (a^2)]) (exp_le_exp.mpr hg)
          (exp_pos _).le (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  unfold density
  calc
    _ ≤ (-130000*a^2 * ‖v 0 x‖^2) * exp (g S a 0 x) := by
      linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖v 0 x‖)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith only [gradSq_nonneg (truncateSpace χ v 0) x,
        mul_le_mul_of_nonneg_right hF (sq_nonneg ‖truncateSpace χ v 0 x‖),
        mul_le_mul_of_nonneg_left htr (sq_nonneg a)]

end Slab
end CriticalFlow
