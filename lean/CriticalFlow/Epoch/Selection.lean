-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Polynomial

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

def edge (a b B : ℝ) : ℝ → ℝ := (Icc a b).indicator fun _ => B

lemma edge_int (a b B : ℝ) (hab : a ≤ b) (hb : 0 ≤ B) (I : Set ℝ) :
    IntegrableOn (edge a b B) I ∧ ∫ s in I, edge a b B s ≤ (b-a)*B := by
  have hi : IntegrableOn (fun _ : ℝ => B) (Icc a b) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have he : Integrable (edge a b B) := hi.integrable_indicator measurableSet_Icc
  refine ⟨he.integrableOn,?_⟩
  calc
    _ ≤ ∫ s in univ, edge a b B s :=
      setIntegral_mono_set he.integrableOn
        (Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => hb) _)
        (Eventually.of_forall (subset_univ _))
    _ = _ := by
      rw [setIntegral_univ,edge,integral_indicator measurableSet_Icc,setIntegral_const,
        smul_eq_mul,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

lemma high_power {N v : ℝ} (hn : 0 < N) (hv : N^18 ≤ v) :
    v ≤ (N^2)⁻¹ * v^(10/9:ℝ) := by
  have hp := (pow_pos hn 18).trans_le hv
  have h : N^2 ≤ v^(1/9:ℝ) := by
    have he := rpow_le_rpow (pow_nonneg hn.le 18) hv (by norm_num : (0:ℝ) ≤ 1/9)
    rw [← rpow_natCast N 18, ← rpow_mul hn.le] at he
    norm_num at he
    exact he
  rw [show (10/9:ℝ) = 1/9+1 by norm_num,rpow_add_one hp.ne',
    le_inv_mul_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_right h hp.le

/-- A single time at which the excess is large and the cost of
smoothing is affordable. The time and both margins are quantitative.
The extra predicate allows discarding any null set of bad slices. -/
theorem select_time {s N : ℝ} {E g : ℝ → ℝ} {P : ℝ → Prop}
    (hs : -1 ≤ s) (hs' : s ≤ 0) (hn : 2 ≤ N)
    (he : ∀ y ∈ Ioo s 0, 0 ≤ E y)
    (hg : ∀ y ∈ Ioo s 0, 0 ≤ g y)
    (hp : ∀ᵐ y ∂volume.restrict (Ioo s 0), P y)
    (hi : IntegrableOn E (Ioo s 0))
    (hE : IntegrableOn (fun y => E y ^ (10/9:ℝ)) (Ioo s 0))
    (hG : IntegrableOn g (Ioo s 0))
    (he₁ : 8/N ≤ ∫ y in Ioo s 0, E y)
    (he₂ : ∫ y in Ioo s 0, E y^(10/9:ℝ) ≤ N)
    (hg₂ : ∫ y in Ioo s 0, g y ≤ N) :
    ∃ y ∈ Ioo s 0, P y ∧ s + (N^20)⁻¹ ≤ y ∧ y ≤ -(N^20)⁻¹ ∧
      N⁻¹ ≤ E y ∧ g y ≤ N^20 := by
  let m := (N^20)⁻¹
  let J := Ioo s 0
  let w := (N^2)⁻¹
  have hn' : 0 < N := by linarith
  have hw : 0 < w := by unfold w; positivity
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨hL,hL'⟩ := edge_int s (s+m) (N^18) (by linarith) (by positivity) J
  obtain ⟨hR,hR'⟩ := edge_int (-m) 0 (N^18) (by linarith) (by positivity) J
  have hconst : IntegrableOn (fun _ : ℝ => N⁻¹) J :=
    integrableOn_const (by unfold J; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hc : ∫ _y in J, N⁻¹ ≤ N⁻¹ := by
    unfold J
    rw [setIntegral_const,smul_eq_mul, Measure.real,Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  by_contra hnone
  have hmaj : ∀ᵐ y ∂volume.restrict J, E y ≤
      N⁻¹ + w * (E y^(10/9:ℝ)) + w * g y + edge s (s+m) (N^18) y +
      edge (-m) 0 (N^18) y := by
    filter_upwards [hp,ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)] with y hy hy'
    have h₁ := he y hy'
    have h₂ := hg y hy'
    have h₃ : 0 ≤ edge s (s+m) (N^18) y := indicator_nonneg (fun _ _ => by positivity) _
    have h₄ : 0 ≤ edge (-m) 0 (N^18) y := indicator_nonneg (fun _ _ => by positivity) _
    have h₅ := mul_nonneg hw.le (rpow_nonneg h₁ (10/9:ℝ))
    have h₆ := mul_nonneg hw.le h₂
    have h₇ := inv_pos.mpr hn'
    by_cases h : N^18 ≤ E y
    · have hh : E y ≤ w * E y^(10/9:ℝ) := high_power hn' h
      linarith
    by_cases hl : y < s+m
    · rw [show edge s (s+m) (N^18) y = N^18 by unfold edge; exact indicator_of_mem (show y ∈ Icc s (s+m) from ⟨hy'.1.le,hl.le⟩) _]
      linarith
    by_cases hr : -m < y
    · rw [show edge (-m) 0 (N^18) y = N^18 by unfold edge; exact indicator_of_mem (show y ∈ Icc (-m) 0 from ⟨hr.le,hy'.2.le⟩) _]
      linarith
    by_cases hlow : E y < N⁻¹
    · linarith
    have hhi : N^20 < g y := lt_of_not_ge fun hh =>
      hnone ⟨y,hy',hy,le_of_not_gt hl,le_of_not_gt hr,le_of_not_gt hlow,hh⟩
    have hwg : N^18 ≤ w*g y := by
      rw [show N^18 = w*N^20 by unfold w; field_simp]
      exact mul_le_mul_of_nonneg_left hhi.le hw.le
    linarith
  have hv := integral_mono_ae hi
    ((((hconst.add (hE.const_mul w)).add (hG.const_mul w)).add hL).add hR) hmaj
  rw [integral_add' (((hconst.add (hE.const_mul w)).add (hG.const_mul w)).add hL) hR,
    integral_add' ((hconst.add (hE.const_mul w)).add (hG.const_mul w)) hL,
    integral_add' (hconst.add (hE.const_mul w)) (hG.const_mul w),
    integral_add' hconst (hE.const_mul w),integral_const_mul,integral_const_mul] at hv
  have hwN : w*N = N⁻¹ := by unfold w; field_simp
  have hmN : m*N^18 = w := by unfold m w; field_simp
  have hw' : w ≤ N⁻¹ := by rw [← hwN]; exact le_mul_of_one_le_right hw.le (by linarith)
  have hE' := mul_le_mul_of_nonneg_left he₂ hw.le
  have hG' := mul_le_mul_of_nonneg_left hg₂ hw.le
  have hsN : 8/N = 8*N⁻¹ := div_eq_mul_inv _ _
  unfold J at *
  linarith only [hv,he₁,hc,hL',hR',hwN,hmN,hw',hE',hG',hsN,inv_pos.mpr hn']

end Regular
end CriticalFlow
