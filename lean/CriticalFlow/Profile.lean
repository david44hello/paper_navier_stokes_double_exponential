-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.BallAnalysis

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open Real

namespace Counting

lemma tail_nn (u : Velocity) (a : ℝ) : 0 ≤ initialTail u a :=
  integral_nonneg fun _ => sq_nonneg _

theorem profile_bound {W D : ℝ} (hW : RowBound W) (hw : 0 < W)
    (hd : 1 ≤ D) (hD : HolderOnBalls D) (sp : TailSplitting) :
    ∃ b Q C : ℝ, 0 < b ∧ 0 < Q ∧ 1 ≤ C ∧
    ∀ a : ℝ, 0 < a → a ≤ b → ∀ (u : Velocity) (p : Pressure),
      ClassicalFlow u p (Ico (-1) 0) →
      ∃ g : Site → ℝ, (∀ k, 0 ≤ g k) ∧
      (∀ F : Finset Site, ∑ k ∈ F, (g k)^(5/3:ℝ) ≤ (Q*initialTail u a)^(5/3:ℝ)) ∧
      ∀ x ∈ Ico (-1:ℝ) 0, ∀ k, fRow u x k ≤ C*(a^2 + g k) := by
  obtain ⟨V,b,hv,hb,hs⟩ := sp
  have hv' : 0 < V := by linarith
  have hd' : 0 < D := by linarith
  refine ⟨b,(1+81*W)*V,1+2*D*(V^2+1),hb,by positivity,
    le_add_of_nonneg_right (by positivity),?_⟩
  intro a ha ha' u p hu
  obtain ⟨v,hvc,hvB,hi,hM⟩ := hs a ha ha' u p hu
  let w := u-v
  refine ⟨gRow w,gRow_nn w,?_,?_⟩
  · intro F
    have hh := tail_nn u a
    have hj : 81*W ≤ (1+81*W)^(5/3:ℝ) := by
      have h : 1 ≤ 1+81*W := by linarith
      have h' := rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ) ≤ 5/3)
      rw [rpow_one] at h'
      linarith
    calc
      _ ≤ _ := overlap_sum hW F w hi
      _ ≤ (1+81*W)^(5/3:ℝ) * (V*initialTail u a)^(5/3:ℝ) :=
        mul_le_mul hj hM (moment_nn _ _ _) (by positivity)
      _ = _ := by rw [mul_assoc (1+81*W),mul_rpow (by positivity : 0 ≤ 1+81*W) (by positivity)]
  · intro x hx k
    have hwc : ContinuousOn (Function.uncurry w) (region univ 0) :=
      (hu.velocity.continuousOn.mono (show region univ 0 ⊆ Ico (-1:ℝ) 0 ×ˢ univ from
        fun _ hz => ⟨⟨hz.1.1.le,hz.1.2⟩,trivial⟩)).sub hvc
    have hsub := tube_subset hx.2.le k 1
    have hsub' := tube_subset le_rfl k 1
    obtain ⟨hiw,hbw⟩ := hD.higher w k x hx
      ((hwc.mono hsub').aestronglyMeasurable (tube_measurable _ _ _)) (hi.mono_set hsub')
    obtain ⟨hiv,hbv⟩ := hD.bounded v k x (V*a) hx (by positivity) (hvc.mono hsub)
      (fun z hz => hvB z (hsub hz))
    have he : v+w = u := by unfold w; abel
    have htri := hD.triangle v w (tube k 1 x) hiv hiw
    rw [he] at htri
    have hg := gRow_nn w k
    calc
      _ ≤ 2*(D*(V*a)^2 + D*gRow w k) :=
        htri.trans (by gcongr)
      _ = 2*D*V^2*a^2 + 2*D*gRow w k := by ring
      _ ≤ _ := by
        rw [mul_add (1+2*D*(V^2+1))]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a))
          (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hd'.le (sq_nonneg V)]) hg)

def volumeTwo : ℝ := volume.real (ball (0:Space) 2)

theorem volumeTwo_nn : 0 ≤ volumeTwo := ENNReal.toReal_nonneg

/-- Split the initial energy into its charged and bounded parts. -/
theorem initial_local {u : Velocity} {p : Pressure} (hu : ClassicalFlow u p (Ico (-1) 0))
    {a ε : ℝ} (he : 0 ≤ ε) {k : Site} (hk : siteCharge u a k < ε) :
    energy (u (-1)) (ball (point k) 2) ≤ (1+volumeTwo)*(ε+a^2) := by
  let f := u (-1)
  let B := ball (point k) 2
  let H := {z | a/2 < ‖f z‖}
  let d := fun z => ‖f z‖^2
  have hfc : Continuous f := hu.continuous_slice (by simp)
  have hm : MeasurableSet H := measurableSet_lt measurable_const hfc.norm.measurable
  have hi : IntegrableOn d B :=
    ((hfc.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (point k) 2)).mono_set ball_subset_closedBall
  have hc : IntegrableOn (fun _ : Space => a^2) B :=
    integrableOn_const measure_ball_lt_top.ne
  have hi' := Integrable.indicator hi hm
  have ht : ∀ z : Space, d z ≤ H.indicator d z + a^2 := by
    intro z
    by_cases hz : z ∈ H
    · rw [indicator_of_mem hz]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hh : ‖f z‖ ≤ a/2 := le_of_not_gt hz
      rw [indicator_of_notMem hz,zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg (f z)]) _
  have ha' : ∫ z in B, H.indicator d z < ε := by
    rw [integral_indicator hm,Measure.restrict_restrict hm,inter_comm]
    exact hk
  have hv : volume.real B = volumeTwo := by
    unfold B volumeTwo Measure.real
    rw [EuclideanSpace.volume_ball_fin_three,EuclideanSpace.volume_ball_fin_three]
  calc
    _ ≤ ∫ z in B, (H.indicator d z + a^2) :=
      integral_mono hi (hi'.add hc) ht
    _ = (∫ z in B, H.indicator d z) + volumeTwo * a^2 := by
      rw [integral_add hi' hc,setIntegral_const,smul_eq_mul,hv]
    _ ≤ _ := by linarith [sq_nonneg a,mul_nonneg volumeTwo_nn he]

end Counting
end CriticalFlow
