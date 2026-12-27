-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Profile

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open Real

namespace Counting

/-- Parameters and the hypotheses on one selected sphere. -/
structure ShellData (u : Velocity) (p : Pressure) (g : Site → ℝ) (E : ℝ → ℝ)
    (a ε R t W C : ℝ) : Prop where
  flow : ClassicalFlow u p (Ico (-1) 0)
  time : t ∈ Ioo (-1/2:ℝ) 0
  radius : 20 ≤ R
  ep : 0 < ε
  wp : 0 < W
  rows : RowBound W
  cp : 1 ≤ C
  gp : ∀ j, 0 ≤ g j
  bounded : ∃ B, ∀ j, g j ≤ B
  profile : ∀ x ∈ Ico (-1:ℝ) 0, ∀ j, fRow u x j ≤ C * (a^2+g j)
  shell : ∀ l, |‖point l‖-R| ≤ 10 → pressureSum g l ≤ ε
  low : ∀ k, ‖point k‖ ≤ R → siteCharge u a k < ε
  env : Envelope u R t E
  interior : ∀ x ∈ Icc (-1) t, ∀ j, ‖point j‖ ≤ R → fRow u x j ≤ C*E x

variable {u : Velocity} {p : Pressure} {g : Site → ℝ} {E : ℝ → ℝ}
  {a ε R t W C : ℝ} (d : ShellData u p g E a ε R t W C)

namespace ShellData
include d

lemma active {x : ℝ} (hx : x ∈ Icc (-1) t) : x ∈ Ico (-1:ℝ) 0 :=
  ⟨hx.1,hx.2.trans_lt d.time.2⟩

lemma exterior_neighbor {x : ℝ} (hx : x ∈ Icc (-1) t) {k j : Site} (hk : ‖point k‖ ≤ R)
    (hj : R < ‖point j‖) (hn : dist (point k) (point j) ≤ 3) :
    fRow u x j ≤ C * (ε+a^2) := by
  obtain ⟨B,hB⟩ := d.bounded
  have h := shell_point d.gp hB d.rows d.shell hk hn hj
  exact (d.profile x (d.active hx) j).trans (mul_le_mul_of_nonneg_left
    (by linarith) (zero_le_one.trans d.cp))

lemma row_estimate {x : ℝ} (hx : x ∈ Icc (-1) t) {k : Site} (hk : ‖point k‖ ≤ R) :
    Summable (fun j => siteKernel k j * fRow u x j) ∧
    pressureSum (fRow u x) k ≤ (W*C + 16*C*(W+1)) * (E x + (ε+a^2)) := by
  obtain ⟨B,hB⟩ := d.bounded
  have hc := zero_le_one.trans d.cp
  have hw := d.wp.le
  have he := d.ep.le
  have hn := d.env.nn x hx
  obtain ⟨hi,hu⟩ := full_budget hc (sq_nonneg a) hn (fun j => cubic_nn u (tube j 1 x))
    d.gp hB (d.profile x (d.active hx)) (d.interior x hx) d.rows d.shell hk
  refine ⟨hi,hu.trans ?_⟩
  rw [add_mul (W*C),mul_assoc W C]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc) hw) ?_
  rw [mul_assoc (16*C)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul W,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hw) (by linarith [sq_nonneg a])

lemma adjacent {x : ℝ} (hx : x ∈ Icc (-1) t) {k j : Site} (hk : ‖point k‖ ≤ R)
    (hn : dist (point k) (point j) ≤ 3) :
    fRow u x j ≤ C * (E x + (ε+a^2)) := by
  have hc := zero_le_one.trans d.cp
  rcases le_or_gt (‖point j‖) R with hj|hj
  · exact (d.interior x hx j hj).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (add_nonneg d.ep.le (sq_nonneg _))) hc)
  exact (d.exterior_neighbor hx hk hj hn).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (d.env.nn x hx)) hc)

lemma primitive_nn {x : ℝ} (hx : x ∈ Icc (-1) t) :
    0 ≤ ∫ s in (-1:ℝ)..x, E s := by
  rw [intervalIntegral.integral_of_le hx.1]
  exact setIntegral_nonneg measurableSet_Ioc fun s hs => d.env.nn s ⟨hs.1.le,hs.2.trans hx.2⟩

lemma kinetic_neighbor {D : ℝ} (hd : 1 ≤ D) (hD : HolderOnBalls D)
    (cal : CompactCylinderCalculus)
    {x : ℝ} (hx : x ∈ Icc (-1) t) {k j : Site} (hk : ‖point k‖ ≤ R)
    (hn : dist (point k) (point j) ≤ 3) :
    moment u 2 (tube j 1 x) ≤ (∫ s in (-1:ℝ)..x, E s) + D*C*(ε+a^2) := by
  have hc := zero_le_one.trans d.cp
  have he := d.ep
  have hd' := zero_le_one.trans hd
  have hx' := d.active hx
  rcases le_or_gt (‖point j‖) R with hj|hj
  · rw [cal.kinetic_integral u d.flow.velocity x hx' j]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hkin := cal.kinetic_cont u d.flow.velocity x hx' j
    rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1]
    exact setIntegral_mono_on (hkin.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (d.env.cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      (fun s hs => d.env.kinetic_le ⟨hs.1.le,hs.2.trans hx.2⟩ hj ⟨hs.1.le,le_rfl⟩)
  · refine le_add_of_nonneg_of_le (d.primitive_nn hx) ?_
    rw [mul_assoc]
    exact (hD.lower u j x hx' (local_integrable d.flow.velocity hx' (by norm_num) _ _)).trans
      (mul_le_mul_of_nonneg_left (d.exterior_neighbor hx hk hj hn) hd')

lemma kinetic_double {D : ℝ} (hd : 1 ≤ D) (hD : HolderOnBalls D)
    (cal : CompactCylinderCalculus)
    {x : ℝ} (hx : x ∈ Icc (-1) t) {k : Site} (hk : ‖point k‖ ≤ R) :
    moment u 2 (tube k 2 x) ≤ 256*W *
      ((∫ s in (-1:ℝ)..x, E s) + D*C*(ε+a^2)) := by
  obtain ⟨F,hc,hn,hcov⟩ := near_cover d.rows k
  have h := integral_near hcov (d := density u 2) (fun _ => rpow_nonneg (norm_nonneg _) _)
    (local_integrable d.flow.velocity (d.active hx) (by norm_num))
  refine h.trans ?_
  have hpos := d.primitive_nn hx
  have he := d.ep
  have hc' := zero_le_one.trans d.cp
  have hd' := zero_le_one.trans hd
  calc
    _ ≤ ∑ _j ∈ F, ((∫ s in (-1:ℝ)..x, E s) + D*C*(ε+a^2)) :=
      Finset.sum_le_sum fun j hj => d.kinetic_neighbor hd hD cal hx hk (hn j hj)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma cubic_double {x : ℝ} (hx : x ∈ Icc (-1) t) {k : Site} (hk : ‖point k‖ ≤ R) :
    cubic u (tube k 2 x) ≤ (1+256*W)*C*(E x + (ε+a^2)) := by
  obtain ⟨F,hc,hn,hcov⟩ := near_cover d.rows k
  have h := integral_near hcov (d := density u 3) (fun _ => rpow_nonneg (norm_nonneg _) _)
    (local_integrable d.flow.velocity (d.active hx) (by norm_num))
  let B := C*(E x + (ε+a^2))
  have he := d.ep
  have hw := d.wp
  have hx' := d.env.nn x hx
  have hc' := zero_le_one.trans d.cp
  have hB : 0 ≤ B := by unfold B; positivity
  have hmass : moment u 3 (tube k 2 x) ≤ ((1+256*W)*B)^(3/2:ℝ) := by
    refine h.trans ?_
    calc
      _ ≤ ∑ _j ∈ F, B^(3/2:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        change moment u 3 (tube j 1 x) ≤ _
        rw [← cubic_pow]
        exact rpow_le_rpow (cubic_nn _ _) (d.adjacent hx hk (hn j hj)) (by norm_num)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_rpow (by positivity : 0 ≤ 1+256*W) hB]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hv := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+256*W)
          (by norm_num : (1:ℝ) ≤ 3/2)
        rw [rpow_one] at hv
        linarith
  unfold cubic
  refine (rpow_le_rpow (moment_nn _ _ _) hmass (by norm_num : (0:ℝ) ≤ 2/3)).trans ?_
  rw [← rpow_mul (by positivity : 0 ≤ (1+256*W)*B)]
  norm_num [B,mul_assoc]

end ShellData

end Counting
end CriticalFlow
