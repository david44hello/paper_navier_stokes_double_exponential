-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.TraceEnergy

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

theorem l2_scale {v : Space → Space} (hv : MemLp v 2 volume) {r : ℝ} (hr : r ≠ 0) :
    MemLp (fun x => v (r • x)) 2 volume := by
  have hm := hv.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume hr)
  exact (memLp_two_iff_integrable_sq_norm hm).mpr (hv.norm.integrable_sq.comp_smul hr)

theorem testing_scaled (f φ : Space → Space) (x : Space) {r : ℝ} (hr : 0 < r) :
    pairing (dilate f x r) φ =
      r * (r^3)⁻¹ * pairing f (fun y => φ (r⁻¹ • (-x+y))) := by
  let F := fun y => inner ℝ (f y) (φ (r⁻¹ • (-x+y)))
  have he : (fun y => inner ℝ (dilate f x r y) (φ y)) = fun y => r * F (x+r • y) := by
    funext y
    simp [dilate,F,real_inner_smul_left,← add_assoc,inv_smul_smul₀ hr.ne']
  rw [pairing,he,integral_const_mul,integral_translate_scale _ _ hr,← mul_assoc]
  rfl

theorem trace_scale {u : Velocity} {T r : ℝ} {v : Space → Space}
    (hv : weakTrace u T v) (hr : 0 < r) (x : Space) :
    weakTrace (rescale u x T r) 0 (dilate v x r) := by
  have hv' := hv.1.comp_measurePreserving (measurePreserving_add_left (volume : Measure Space) x)
  refine ⟨(l2_scale hv' hr.ne').const_smul r,?_⟩
  intro φ hφ
  let ψ := fun y => φ (r⁻¹ • (-x+y))
  have hψ : MemLp ψ 2 volume := (l2_scale hφ (inv_ne_zero hr.ne')).comp_measurePreserving
    (measurePreserving_add_left (volume : Measure Space) (-x))
  have ht : Tendsto (fun s => T + r^2*s) (𝓝[<] (0:ℝ)) (𝓝[<] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun s => T + r^2*s) := by fun_prop
      simpa using h.continuousWithinAt (x := 0) (s := Iio 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) hs)
  change Tendsto (fun s => pairing (dilate (u (T+r^2*s)) x r) φ)
    (𝓝[<] 0) (𝓝 (pairing (dilate v x r) φ))
  simp_rw [fun f => testing_scaled f φ x hr]
  exact ((hv.2 _ hψ).comp ht).const_mul _

theorem singular_scale {u : Velocity} {x : Space} {T r : ℝ}
    (hs : x ∈ singularSet u T) (hr : 0 < r) :
    singular (rescale u x T r) univ (Ico (-1) 0) 0 0 := by
  refine ⟨trivial,?_⟩
  intro ρ hρ B
  let δ := min r (r*ρ)
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ r := min_le_left _ _
  have h₂ : δ ≤ r*ρ := min_le_right _ _
  obtain ⟨s,hs',y,hy,hbig⟩ := hs.2 δ hδ (B/r)
  have htime : T+r^2*((s-T)/r^2) = s := by field_simp; ring
  have hx : x + r • (r⁻¹ • (y-x)) = y := by rw [smul_inv_smul₀ hr.ne']; abel
  refine ⟨(s-T)/r^2,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,r⁻¹ • (y-x),⟨trivial,?_⟩,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [hs'.2.1]
  · exact div_neg_of_neg_of_pos (sub_neg.mpr hs'.2.2) (by positivity)
  · rw [lt_div_iff₀ (by positivity)]
    linarith [hs'.2.1,pow_le_pow_left₀ hδ.le h₂ 2]
  · exact div_neg_of_neg_of_pos (sub_neg.mpr hs'.2.2) (by positivity)
  · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr,← dist_eq_norm]
    exact (mem_ball.mp hy.2).trans_le h₂
  · rw [rescale,htime,norm_dilate _ _ hr,hx,mul_comm]
    exact (div_lt_iff₀ hr).mp hbig

end CriticalFlow
