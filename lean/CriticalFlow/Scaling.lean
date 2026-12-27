-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Annular

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

theorem norm_dilate (f : Space → Space) (x : Space) {r : ℝ} (hr : 0 < r) (y : Space) :
    ‖dilate f x r y‖ = r * ‖f (x+r • y)‖ := by
  simp [dilate,norm_smul,abs_of_pos hr]

theorem integral_translate_scale (f : Space → ℝ) (x : Space) {r : ℝ} (hr : 0 < r) :
    (∫ y : Space, f (x+r • y)) = (r^3)⁻¹ * ∫ z, f z := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun y => f (x+y)) r (hR := hr.le)
  rw [integral_add_left_eq_self,smul_eq_mul] at h
  simpa only [Space,finrank_euclideanSpace_fin] using h

theorem scaled_energy (f : Space → Space) (x : Space) {r : ℝ} (hr : 0 < r)
    {E F : Set Space} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : ∀ y, y ∈ E ↔ x + r • y ∈ F) :
    energy (dilate f x r) E = energy f F / r := by
  have key : E.indicator (fun y => ‖dilate f x r y‖^2) = fun y =>
      r^2 * F.indicator (fun z => ‖f z‖^2) (x+r • y) := by
    funext y
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy,indicator_of_mem ((h y).mp hy),norm_dilate f x hr,mul_pow]
    · rw [indicator_of_notMem hy,indicator_of_notMem (mt (h y).mpr hy),mul_zero]
  unfold energy
  rw [← integral_indicator hE,← integral_indicator hF,key,integral_const_mul,
    integral_translate_scale _ _ hr]
  field_simp

theorem scaled_annulus (f : Space → Space) (x : Space) {r : ℝ} (hr : 0 < r) (l K : ℝ) :
    energy (dilate f x r) (annulus 0 l K) = energy f (annulus x (l*r) (K*r)) / r := by
  refine scaled_energy f x hr (measurable_annulus _ _ _) (measurable_annulus _ _ _) ?_
  intro y
  simp only [annulus,mem_ofPred_eq,dist_eq_norm,sub_zero,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  rw [mul_comm l r,mul_comm K r,mul_lt_mul_iff_right₀ hr,mul_lt_mul_iff_right₀ hr]

theorem dilate_cube (f : Space → Space) (x : Space) {r : ℝ} (hr : 0 < r) :
    cubeMass (dilate f x r) univ = cubeMass f univ := by
  unfold cubeMass
  simp only [Measure.restrict_univ,norm_dilate f x hr,mul_pow]
  rw [integral_const_mul,integral_translate_scale (fun z => ‖f z‖^3) x hr]
  field_simp

theorem dilate_integrable {f : Space → Space} (x : Space) {r : ℝ} (hr : 0 < r)
    (h : IntegrableOn (fun z => ‖f z‖^3) univ volume) :
    Integrable (fun y => ‖dilate f x r y‖^3) volume := by
  rw [integrableOn_univ] at h
  have h₀ := (measurePreserving_add_left (volume : Measure Space) x).integrable_comp_of_integrable h
  simp only [norm_dilate f x hr,mul_pow]
  exact (h₀.comp_smul hr.ne').const_mul _

theorem tail_of_cube {f : Space → Space} {a : ℝ} (ha : 0 < a) (hm : Measurable f)
    (hi : Integrable (fun x => ‖f x‖^3) volume) : tailEnergy f a ≤ cubeMass f univ / a := by
  let E := {x | a < ‖f x‖}
  have he : MeasurableSet E := measurableSet_lt measurable_const hm.norm
  have hpos : 0 ≤ cubeMass f univ := integral_nonneg fun x => by positivity
  by_cases he' : IntegrableOn (fun x => ‖f x‖^2) E volume
  · rw [le_div_iff₀ ha,mul_comm,tailEnergy,energy,← integral_const_mul]
    unfold cubeMass
    rw [Measure.restrict_univ]
    apply le_trans _ (setIntegral_le_integral (s := E) hi (Eventually.of_forall fun _ => by simp))
    apply setIntegral_mono_on (he'.const_mul _) hi.integrableOn he
    intro x hx
    rw [show ‖f x‖^3 = ‖f x‖ * ‖f x‖^2 by ring]
    exact mul_le_mul_of_nonneg_right (le_of_lt hx) (sq_nonneg _)
  · unfold tailEnergy energy
    rw [integral_undef he']
    exact div_nonneg hpos ha.le

end CriticalFlow
