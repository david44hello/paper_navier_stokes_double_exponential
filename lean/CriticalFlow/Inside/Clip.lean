-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.First

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

def clipped (f : Flow c U P A R) : Velocity := fun t x => f.χ x • U t x

lemma clipped_eq (f : Flow c U P A R) (t : ℝ) {x : Space}
    (hx : x ∈ ball 0 (3*R/4)) : clipped f t x = U t x := by
  rw [clipped,f.data.χ_one x hx,one_smul]

lemma clipped_zero (f : Flow c U P A R) (t : ℝ) {x : Space}
    (hx : x ∉ tsupport f.χ) : clipped f t x = 0 := by
  rw [clipped,image_eq_zero_of_notMem_tsupport hx,zero_smul]

lemma clipped_cont (f : Flow c U P A R) :
    ContinuousOn (Function.uncurry (clipped f)) (Icc (-1:ℝ) 0 ×ˢ univ) := by
  have hc : ContinuousOn (Function.uncurry (clipped f)) (Icc (-1:ℝ) 0 ×ˢ ball 0 R) :=
    (f.data.χ_smooth.continuous.comp continuous_snd).continuousOn.smul f.raw
  intro z hz
  by_cases hx : z.2 ∈ tsupport f.χ
  · have h := f.data.χ_supp hx
    refine (hc z ⟨hz.1,h⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Prod.snd ⁻¹' ball (0:Space) R,(isOpen_ball.preimage continuous_snd).mem_nhds h,
      fun _ hw => ⟨hw.2.1,hw.1⟩⟩
  · have hzero : Function.uncurry (clipped f) =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [((isClosed_tsupport f.χ).isOpen_compl.preimage
        (continuous_snd : Continuous fun x : ℝ × Space => x.2)).mem_nhds hx] with w hw
      exact clipped_zero f w.1 hw
    exact (continuousAt_const.congr hzero.symm).continuousWithinAt

lemma clipped_mass (f : Flow c U P A R) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0) :
    Integrable (fun x => ‖clipped f t x‖^3) ∧ cubeMass (clipped f t) univ ≤ A^3 := by
  have hcz (x : Space) (hx : x ∉ ball (0:Space) (2*R)) : clipped f t x = 0 :=
    clipped_zero f t (fun hx' => hx (ball_subset_ball
      (by linarith [f.data.hR100] : R ≤ 2*R) (f.data.χ_supp hx')))
  have hcont : Continuous (clipped f t) := (clipped_cont f).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  have hi : Integrable (fun x => ‖clipped f t x‖^3) volume := by
    apply ((hcont.norm.pow 3).integrable_of_hasCompactSupport)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*R)) ?_
    intro x hx
    by_contra h
    exact hx (by simp [hcz x (fun hz => h (ball_subset_closedBall hz))])
  obtain ⟨hu,hb⟩ := f.data.crit t ht
  refine ⟨hi,?_⟩
  unfold cubeMass
  rw [setIntegral_univ,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := ball (0:Space) (2*R)) (fun x hx => by simp [hcz x hx])]
  refine (setIntegral_mono_on hi.integrableOn hu measurableSet_ball ?_).trans hb
  intro x _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 3
  rw [clipped,norm_smul,norm_of_nonneg (f.data.χ_bounds x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (f.data.χ_bounds x).2

lemma norm_cube {v : Space → Space} (hc : Continuous v) {S : Set Space}
    (hi : IntegrableOn (fun x => ‖v x‖^3) S) :
    (excessNorm v 0 S)^3 = cubeMass v S := by
  have he : excess v 0 = fun x => ‖v x‖ := by
    ext x
    simp [excess]
  have hm : MemLp (fun x => ‖v x‖) 3 (volume.restrict S) := by
    rw [← integrable_norm_rpow_iff hc.norm.aestronglyMeasurable (by norm_num) (by norm_num)]
    simpa [IntegrableOn] using hi
  unfold excessNorm cubeMass
  rw [he,← toReal_eLpNorm,MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hm]
  have hn : 0 ≤ ∫ x in S, ‖v x‖^3 := integral_nonneg fun _ => by positivity
  norm_num
  rw [ENNReal.toReal_ofReal (by positivity),← rpow_natCast _ 3,← rpow_mul hn]
  norm_num

end Inside
end CriticalFlow
