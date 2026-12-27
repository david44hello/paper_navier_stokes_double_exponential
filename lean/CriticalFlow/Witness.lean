-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Examples
public import CriticalFlow.WholeSpace
public import CriticalFlow.LocalHeat

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open LocalHeat

private theorem scale_seed {v : Space → Space} (hc : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport v) (hv' : v 0 ≠ 0) (hdiv : ∀ x, divV v x = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f : Space → Space, Continuous f ∧ MemLp f 2 volume ∧
      (∀ x, ‖f x‖ ≤ ε) ∧ SolenoidalDist f ∧ f 0 ≠ 0 := by
  obtain ⟨B,hB⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuous.continuousOn
  have hb : 0 < B := lt_of_lt_of_le (norm_pos_iff.mpr hv') (hB 0 (subset_tsupport v hv'))
  let r := ε/B
  have hr : 0 < r := by unfold r; positivity
  let f := fun x => r • v x
  have hf : ContDiff ℝ ∞ f := hc.const_smul r
  have hsf : HasCompactSupport f := HasCompactSupport.smul_left (f := fun _ : Space => r) hs
  have hs₂ : HasCompactSupport (fun x => ‖f x‖^2) := by
    simp only [sq]
    exact hsf.norm.mul_right
  have hi : Integrable (fun x => ‖f x‖^2) :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport hs₂
  refine ⟨f,hf.continuous,(memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable).mpr hi,
    ?_,?_,smul_ne_zero hr.ne' hv'⟩
  · intro x
    by_cases hx : x ∈ tsupport v
    · change ‖r • v x‖ ≤ ε
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_left (hB x hx) hr.le).trans_eq (div_mul_cancel₀ ε hb.ne')
    · simpa [f,image_eq_zero_of_notMem_tsupport hx] using he.le
  · apply Truncation.distSolenoidal_of_divV_eq_zero (v := f) (hf.of_le (by simp))
    intro x
    have hx := hdiv x
    have hd' : fderiv ℝ f x = r • fderiv ℝ v x :=
      (hc.differentiable (by simp) x).hasFDerivAt.const_smul r |>.fderiv
    unfold divV dx at hx ⊢
    rw [hd']
    change ∑ i, r * (fderiv ℝ v x (direction i)) i = 0
    rw [← Finset.mul_sum,hx,mul_zero]

/-- The solenoidal extension of a constant vector gives a compactly
supported smooth nonzero seed below any prescribed positive speed. -/
theorem compact_seed {ε : ℝ} (he : 0 < ε) :
    ∃ f : Space → Space, Continuous f ∧ MemLp f 2 volume ∧
      (∀ x, ‖f x‖ ≤ ε) ∧ SolenoidalDist f ∧ f 0 ≠ 0 := by
  let g := fun _ : Space => direction 0
  have hg : ContDiffOn ℝ ∞ g (ball (0:Space) (2*1)) := contDiffOn_const
  have hd (y : Space) (_ : y ∈ ball (0:Space) (2*1)) : divV g y = 0 := by
    simp [g,divV,dx]
  let v := solenoidalExtension g sliceCutoff 1
  have hc : ContDiff ℝ ∞ v :=
    contDiff_solenoidalExtension one_pos isSliceCutoff_sliceCutoff hg
  have hv : v 0 = direction 0 := solenoidalExtension_eq_on_ball one_pos
    isSliceCutoff_sliceCutoff hg hd 0 (mem_ball_self one_pos)
  have hv' : v 0 ≠ 0 := by
    intro h
    have hn : ‖v 0‖ = 1 := hv ▸ norm_direction_log 0
    simp [h] at hn
  have hs : HasCompactSupport v := hasCompactSupport_solenoidalExtension
    one_pos isSliceCutoff_sliceCutoff
  exact scale_seed hc hs hv' (divV_solenoidalExtension_eq_zero one_pos
    isSliceCutoff_sliceCutoff hg) he

/-- Under the stated small-data mild theorem and classical scaling,
the hypotheses of Theorem 5.1 include a nonzero whole-space flow. -/
theorem nonzero_global_example (mild : MildContraction) (sc : ClassicalScaling) :
    ∃ T A : ℝ, 0 < T ∧ 2 ≤ A ∧ ∃ (u : Velocity) (p : Pressure),
      ClassicalFlow u p (Icc 0 T) ∧ critical u univ (Icc 0 T) A ∧
        ∃ t ∈ Ioc 0 T, ∃ x, u t x ≠ 0 := by
  obtain ⟨ε,he,H⟩ := mild
  obtain ⟨f,hf,h₂,hb,hd,h₀⟩ := compact_seed he
  obtain ⟨v,q,hv,_,_,hlim⟩ := H (-1) ε f he.le le_rfl hf.measurable h₂
    (Eventually.of_forall hb) hd
  norm_num at hv
  have hx : ∃ t ∈ Ioo (-1:ℝ) 0, ∃ x, v t x ≠ 0 := by
    by_contra! h
    have heq : (fun t => eLpNorm (v t - f) 2 volume) =ᶠ[𝓝[>] (-1:ℝ)]
        (fun _ => eLpNorm f 2 volume) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1:ℝ) < 0)] with t ht
      have hzero : v t = 0 := funext (h t ht)
      simp [hzero]
    have hz := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
    have hf' := (eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp hz.symm
    have : f = 0 := Measure.eq_of_ae_eq hf' hf continuous_zero
    exact h₀ (by rw [this]; rfl)
  obtain ⟨s,hs,x,hx⟩ := hx
  let z := (-1+s)/2
  have hz₁ : -1 < z := by unfold z; linarith [hs.1]
  have hz₂ : z < s := by unfold z; linarith [hs.1]
  have hS := sc v q _ (Ico 0 (-z)) hv ordConnected_Ioc ordConnected_Ico
    (by rw [interior_Ico]; exact nonempty_Ioo.mpr (by linarith [hs.2])) 0 z 1 one_pos (by
      intro t ht
      constructor <;> linarith [ht.1,ht.2])
  have hp : 0 < s-z := by linarith
  have ht : s-z < -z := by linarith [hs.2]
  obtain ⟨_,B,_,_,hB⟩ := hS.uniform_bounds_on_Icc hp.le ht
  have hA : 2 ≤ max 2 B := le_max_left _ _
  refine ⟨s-z,max 2 B,hp,hA,_,_,hS.restrict_Icc le_rfl hp ht,?_,
    s-z,⟨hp,le_rfl⟩,x,?_⟩
  · intro t h
    exact ⟨(hB t h).2.1.integrableOn,(hB t h).2.2.trans
      ((le_max_right _ _).trans (Regular.grow hA (by decide)))⟩
  · simpa [rescale,dilate,add_sub_cancel] using hx

end CriticalFlow
