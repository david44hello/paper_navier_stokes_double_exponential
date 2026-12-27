-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Holder

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

def ballVolume : ℝ := Real.pi * 4/3

theorem ballVolume_pos : 0 < ballVolume := by unfold ballVolume; positivity

theorem cylinder_volume (t : ℝ) (x : Space) {r R : ℝ} (hR : 0 < R) :
    volume.real (boxTime t r ×ˢ ball x R) = r^2 * (R^3 * ballVolume) := by
  rw [Measure.real, Measure.volume_eq_prod,Measure.prod_prod,boxTime,Real.volume_Ioo,
    sub_sub_cancel,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg r),ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem cylinder_finite (t : ℝ) (x : Space) (r R : ℝ) :
    volume (boxTime t r ×ˢ ball x R) ≠ ⊤ := by
  rw [Measure.volume_eq_prod,Measure.prod_prod,boxTime,Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

lemma mass_from_speed {u : Velocity} {b t r : ℝ} {x : Space}
    (hr : 0 < r) (hb : 0 < b)
    (hi : IntegrableOn (fun z => field u b z ^ 3) (cylinder x t r))
    (h : ∀ z ∈ cylinder x t r, b/2 ≤ field u b z) :
    (b/2)^3 * ballVolume * r^5 ≤ ∫ z in cylinder x t r, field u b z^3 := by
  calc
    _ = ∫ _z in cylinder x t r, (b/2)^3 := by
      rw [setIntegral_const,smul_eq_mul,cylinder,cylinder_volume t x hr]
      ring
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (cylinder_finite _ _ _ _))
      hi (measurableSet_Ioo.prod measurableSet_ball) fun z hz =>
        pow_le_pow_left₀ (by positivity) (h z hz) _

/-- A top close to the marking time is moved forward just enough to
keep the full test cylinder inside the interval where excess is counted. -/
theorem persist_speed {u : Velocity} {J : Set ℝ}
    {x : Space} {s b N C α r d W : ℝ} {D : Finset Site}
    (hW : Counting.RowBound W) (hn : 2 ≤ N)
    (budget : CubeBudget u s b N) (marks : Marked u s b N D)
    (clear : Clear D x) (hb : 0 < b) (hs : s ≤ -(9/16))
    (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < d) (hd' : d ≤ r/4)
    (hsmall : C*(d/r)^α/r ≤ b/4)
    (hcost : hitCost W N < (b/2)^3*ballVolume*d^5)
    (hJ : Ioo (-1:ℝ) 0 ⊆ J) (hs₀ : -1 < s)
    (reg : ∀ t ∈ J, s ≤ t → RegularCylinder u x t r C α)
    (t : ℝ) (ht : t ∈ J) (ht' : t ≤ 0) (hst : s ≤ t) :
    ‖u t x‖ ≤ 2*b := by
  by_contra! hhigh
  let τ := max t (s+d^2)
  have hτs : s+d^2 ≤ τ := le_max_right _ _
  have hτt : t ≤ τ := le_max_left _ _
  have hτ : τ ≤ t+d^2 := max_le (by linarith [sq_nonneg d]) (by linarith)
  have hτ' : s+d^2 < 0 := by nlinarith [show d ≤ 1/4 by linarith]
  have hmem : τ ∈ J := by
    unfold τ
    rcases max_choice t (s+d^2) with e|e
    · rw [e]; exact ht
    · rw [e]; exact hJ ⟨by linarith [sq_nonneg d],hτ'⟩
  have htop : τ ≤ 0 := max_le ht' hτ'.le
  have hh := (reg τ hmem (by linarith [sq_nonneg d])).2 d hd hd'
  have hcenter := (hh t ⟨by linarith,hτt⟩ x (mem_ball_self hd)).trans hsmall
  have hsub : cylinder x τ d ⊆ slab s (ball x 2) := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1],hz.1.2.trans_le htop⟩,
      ball_subset_ball (by linarith : d ≤ 2) hz.2⟩
  obtain ⟨hi,hupper⟩ := unmarked_integral hW hn budget marks clear hsub
  apply hcost.not_ge
  refine (mass_from_speed hd hb hi ?_).trans hupper
  intro z hz
  have h₁ := (hh z.1 ⟨hz.1.1.le,hz.1.2.le⟩ z.2 hz.2).trans hsmall
  have hh' := norm_sub_norm_le (u t x) (u τ x)
  have hh'' := norm_sub_norm_le (u τ x) (u z.1 z.2)
  rw [norm_sub_rev (u τ x)] at hh''
  apply le_trans _ (le_max_left _ _)
  linarith

end Regular
end CriticalFlow
