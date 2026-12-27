-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Far

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

theorem continuous_cyl_integrable {f : ℝ × Space → ℝ} {t r R : ℝ} {x : Space}
    (hc : ContinuousOn f (Icc (t-r^2) t ×ˢ closedBall x R)) :
    IntegrableOn f (boxTime t r ×ˢ ball x R) :=
  (hc.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall x R))).mono_set
    (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)

theorem pressure_test {D : ℝ} (cz : RieszLocalization D) (hd : 1 ≤ D)
    {ε C α : ℝ} (reg : Regularity ε C α)
    {u v p J a₀ M} (dec : Decomposition u v p J a₀ M) (ha : a₀ ≤ 1)
    {x : Space} {t r l : ℝ} (hr : 0 < r) (hl : 2*r ≤ l) (hl' : l ≤ 1)
    (ht : Icc (t-r^2) t ⊆ Ioc (-1:ℝ) 0 ∩ J)
    (hfar : D*r * (2*(D/l) + (2*(l^4)⁻¹)*M) ≤ 1)
    {L : ℝ} (hm : localMass u (boxTime t r ×ˢ ball x l) ≤ L)
    (he : (1+4*D)*L + 4*(r^2*(r^3*ballVolume)) ≤ ε*r^2) :
    RegularCylinder u x t r C α := by
  have hl₀ : 0 < l := by linarith
  have hJ : OrdConnected J := by
    rcases dec.interval with eq|eq
    · rw [eq]; exact ordConnected_Icc
    · rw [eq]; exact ordConnected_Ico
  have hsub : Icc (t-r^2) t ⊆ J := fun _ h => (ht h).2
  obtain ⟨q,h,hh,hqi,hqb,hq⟩ := cz.2 u p J dec.interval dec.flow x t r l hr hl hl' hsub
  have hD := zero_le_one.trans hd
  have hb (z : ℝ × Space) (hz : z ∈ cylinder x t r) :
      |p z.1 z.2 - h z.1 - q z.1 z.2| ≤ 1 := by
    have hs := ht (Ioo_subset_Icc_self hz.1)
    obtain ⟨hi,henergy⟩ := dec.energy_le hs
    have h := far_integral cz (x := x) hl₀
      (u := u z.1) (v := v z.1) (fun y => (dec.mild.2.1 _ hs.1 y).trans ha) hi henergy
    have hn : 0 ≤ ∫ y, outerWeight x l y * ‖u z.1 y‖^2 :=
      integral_nonneg fun y => mul_nonneg (weight_bound _ _ hl₀).1 (sq_nonneg _)
    exact (hq _ hz.1 _ hz.2).trans ((mul_le_mul (mul_le_mul_of_nonneg_left
      (mem_ball.mp hz.2).le hD) h hn (by positivity)).trans hfar)
  have hc : ContinuousOn (Function.uncurry (Counting.gauge p h))
      (Icc (t-r^2) t ×ˢ closedBall x r) :=
    (dec.flow.pressure.continuousOn.mono (prod_mono hsub (subset_univ _))).sub
      (hh.continuousOn.comp continuousOn_fst (fun _ hz => hz.1))
  have hpi := continuous_cyl_integrable
    (hc.abs.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ) ≤ 3/2)))
  have hQ : MeasurableSet (cylinder x t r) := measurableSet_Ioo.prod measurableSet_ball
  have h₄ : IntegrableOn (fun _ : ℝ × Space => (4:ℝ)) (cylinder x t r) :=
    integrableOn_const (cylinder_finite _ _ _ _)
  have hp : pMass (Counting.gauge p h) (cylinder x t r) ≤
      4*(D*L) + 4*(r^2*(r^3*ballVolume)) := by
    calc
      _ ≤ ∫ z in cylinder x t r, 4*|q z.1 z.2|^(3/2:ℝ) + 4 := by
        apply setIntegral_mono_on hpi ((hqi.const_mul 4).add h₄) hQ
        intro z hz
        have h := three_half_sum (hb z hz)
        rw [one_rpow,mul_one] at h
        exact h
      _ = 4*pMass q (cylinder x t r) + 4*(r^2*(r^3*ballVolume)) := by
        rw [integral_add (hqi.const_mul 4) h₄,integral_const_mul,setIntegral_const,smul_eq_mul,
          mul_comm (volume.real _),cylinder,cylinder_volume t x hr]
        rfl
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
        (hqb.trans (mul_le_mul_of_nonneg_left hm hD)) (by norm_num : (0:ℝ) ≤ 4)) _
  have hc' : ContinuousOn (Function.uncurry u) (Icc (t-r^2) t ×ˢ closedBall x l) :=
    dec.flow.velocity.continuousOn.mono (prod_mono hsub (subset_univ _))
  have hu : localMass u (cylinder x t r) ≤ L :=
    (setIntegral_mono_set (continuous_cyl_integrable (hc'.norm.pow 3))
      (Eventually.of_forall fun z => pow_nonneg (norm_nonneg (u z.1 z.2)) 3)
      (Eventually.of_forall (prod_mono (Subset.refl (boxTime t r))
        (ball_subset_ball (by linarith : r ≤ l))))).trans hm
  apply reg _ _ _ dec.flow hJ x t r hr hsub h hh
  linarith only [hu,hp,he]

/-- Early cylinders use the initial regular interval. Later cylinders
use the unmarked excess. The same radius works for both. -/
theorem near_mass {u : Velocity} {s b N t r l X W : ℝ} {x : Space} {D : Finset Site}
    (hW : Counting.RowBound W) (hn : 2 ≤ N) (hb : b ≤ X) (hx : 0 < X)
    (h : CubeBudget u s b N) (marks : Marked u s b N D) (clear : Clear D x)
    (hl : 0 < l) (hl' : l ≤ 1) (ht : t ≤ 0) (ht' : s ≤ t)
    (hc : ContinuousOn (Function.uncurry u) (Icc (t-r^2) t ×ˢ closedBall x l))
    (hearly : ∀ σ ∈ Icc (s-r^2) (s+r^2), ∀ y, ‖u σ y‖ ≤ X) :
    localMass u (boxTime t r ×ˢ ball x l) ≤
      8*hitCost W N + 8*X^3*(r^2*(l^3*ballVolume)) := by
  let Q := boxTime t r ×ˢ ball x l
  have hm : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_ball
  have hi : IntegrableOn (fun z => ‖u z.1 z.2‖^3) Q :=
    continuous_cyl_integrable (hc.norm.pow 3)
  have hconst : IntegrableOn (fun _ : ℝ × Space => 8*X^3) Q :=
    integrableOn_const (cylinder_finite _ _ _ _)
  have hv : (∫ _z in Q, 8*X^3) = 8*X^3*(r^2*(l^3*ballVolume)) := by
    unfold Q
    rw [setIntegral_const,smul_eq_mul,mul_comm (volume.real _), cylinder_volume t x hl]
  rw [← hv]
  rcases le_or_gt s (t-r^2) with hs|hs
  · have hsub : Q ⊆ slab s (ball x 2) :=
      fun _ hz => ⟨⟨hs.trans_lt hz.1.1,hz.1.2.trans_le ht⟩,
        ball_subset_ball (by linarith : l ≤ 2) hz.2⟩
    obtain ⟨hint,hmass⟩ := unmarked_integral hW hn h marks clear hsub
    calc
      _ ≤ ∫ z in Q, 8*field u b z^3 + 8*X^3 := by
        apply setIntegral_mono_on hi ((hint.const_mul 8).add hconst) hm
        intro z _
        change ‖u z.1 z.2‖^3 ≤ 8*field u b z^3 + 8*X^3
        have h₁ : ‖u z.1 z.2‖ - b ≤ field u b z := le_max_left _ _
        have h₂ := field_nn u b z
        rcases le_total X (field u b z) with h'|h'
        · have h₃ := pow_le_pow_left₀ (norm_nonneg _)
            (by linarith : ‖u z.1 z.2‖ ≤ 2*field u b z) 3
          linarith [pow_nonneg hx.le 3]
        · have h₃ := pow_le_pow_left₀ (norm_nonneg _)
            (by linarith : ‖u z.1 z.2‖ ≤ 2*X) 3
          linarith [pow_nonneg h₂ 3]
      _ ≤ _ := by
        rw [integral_add (hint.const_mul 8) hconst,integral_const_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 8)) _
  · have hw : 0 ≤ W := by simpa using hW 0 ∅
    have hn' : 0 < N := by linarith
    have hnn : 0 ≤ hitCost W N := by unfold hitCost; positivity
    refine le_add_of_nonneg_of_le (by positivity) (setIntegral_mono_on hi hconst hm ?_)
    intro z hz
    have hmem : z.1 ∈ Icc (s-r^2) (s+r^2) := ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (hearly z.1 hmem z.2) 3).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

end Regular
end CriticalFlow
