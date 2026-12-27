-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Persistence
public import CriticalFlow.Count

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- The normalized charge at an arbitrary integer site near the singularity. -/
def UnitCharge (a : ℝ) : Prop :=
  ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ (v : Velocity) (q : Pressure),
    ClassicalFlow v q (Ico (-1) 0) → singular v univ (Ico (-1) 0) 0 0 →
    ∃ k : Site, ‖point k‖ ≤ D * (1+(tailEnergy (v (-1)) (a/2))^(5/3 : ℝ)) ∧
      c ≤ energy (v (-1)) (ball (point k) 2 ∩ {z | a/2 < ‖v (-1) z‖})

theorem slice_tail_scale (a : ℝ) {f : Space → Space} (hf : Continuous f) (x : Space)
    {r : ℝ} (hr : 0 < r) :
    tailEnergy (dilate f x r) (a/2) = tailEnergy f (a/(2*r)) / r := by
  have hm : Continuous (dilate f x r) := by unfold dilate; fun_prop
  refine scaled_energy f x hr (measurableSet_lt measurable_const hm.norm.measurable)
    (measurableSet_lt measurable_const hf.norm.measurable) ?_
  intro y
  simp only [mem_ofPred_eq,norm_dilate _ _ hr]
  rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ (by positivity)]
  ring_nf

theorem ball_tail_scale (a : ℝ) {f : Space → Space} (hf : Continuous f) (x y : Space)
    {r : ℝ} (hr : 0 < r) :
    energy (dilate f x r) (ball y 2 ∩ {z | a/2 < ‖dilate f x r z‖}) =
    energy f (ball (x + r • y) (2*r) ∩ {z | a/(2*r) < ‖f z‖}) / r := by
  have hm : Continuous (dilate f x r) := by unfold dilate; fun_prop
  refine scaled_energy f x hr
    (measurableSet_ball.inter (measurableSet_lt measurable_const hm.norm.measurable))
    (measurableSet_ball.inter (measurableSet_lt measurable_const hf.norm.measurable)) ?_
  intro z
  simp only [mem_inter_iff,mem_ofPred_eq,mem_ball,norm_dilate _ _ hr,
    dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  constructor
  · intro h
    refine ⟨by nlinarith [h.1],?_⟩
    rw [div_lt_iff₀ (by positivity)]
    linarith [h.2]
  · intro h
    have h₂ := (div_lt_iff₀ (by positivity : 0 < 2*r)).mp h.2
    refine ⟨?_,?_⟩
    · nlinarith [h.1]
    · linarith [h₂]

/-- Pull the localized charge back to the original coordinates, including
the power of r in the energy and the displacement of the center. -/
theorem charge_of_unit (sc : ClassicalScaling) {a : ℝ} (h : UnitCharge a) : Charge a := by
  obtain ⟨c,D,hc,hD,H⟩ := h
  refine ⟨c,D,hc,hD,?_⟩
  intro T hT u p hu r hr x hx
  have hr' := hr.1
  have hr2 : r^2 ≤ T := by nlinarith [hr.2,sq_sqrt hT.le]
  have htime : T-r^2 ∈ Ico 0 T := ⟨sub_nonneg.mpr hr2,sub_lt_self _ (by positivity)⟩
  have hh := sc _ _ _ (Ico (-1) 0) hu ordConnected_Ico ordConnected_Ico
    (by rw [interior_Ico]; exact nonempty_Ioo.mpr (by norm_num)) x T r hr' (by
      intro s hs'
      constructor
      · linarith [mul_le_mul_of_nonneg_left hs'.1 (sq_nonneg r)]
      · exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) hs'.2))
  obtain ⟨k,hk,he⟩ := H _ _ hh (singular_scale hx hr')
  have hslice : rescale u x T r (-1) = dilate (u (T-r^2)) x r := by
    simp [rescale,sub_eq_add_neg]
  have hf := (hu.smooth_at htime).continuous
  rw [hslice,slice_tail_scale a hf _ hr'] at hk
  rw [hslice,ball_tail_scale a hf _ _ hr',le_div_iff₀ hr'] at he
  refine ⟨x + r • point k,?_,he⟩
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr',mul_comm]
  exact mul_le_mul_of_nonneg_right hk hr'.le

theorem count_of_unit (sc : ClassicalScaling) {a : ℝ} (ha : 0 < a) (h : UnitCharge a) :
    SingularCount a := singular_count_of_charge ha (charge_of_unit sc h)

end CriticalFlow
