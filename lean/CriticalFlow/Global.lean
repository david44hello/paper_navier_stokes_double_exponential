-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Scaling

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- Global speed estimate by the annuli of Section 5, independent of
the later local pressure argument. -/
theorem late_of_annular (sc : ClassicalScaling) {a μ : ℝ} (ha : 0 < a)
    (hμ : 0 < μ) (hu' : μ ≤ 1) (hAnn : AnnularConcentration a μ) : LateBound := by
  obtain ⟨d,hd,han⟩ := hAnn
  let M := fun A : ℝ => 2 + (1/a)*A^3 + A^(1/d)
  have hm : PolynomialBound M := by
    have h := PolynomialBound.id_bound
    exact ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 2)).add
      ((PolynomialBound.constant (by positivity : 0 ≤ 1/a)).mul (h.pow 3))).add
        (h.rpow (by positivity))
  obtain ⟨N,hN,hK⟩ := hm.rpow hd.le
  obtain ⟨C,hC,H⟩ := double_exp_from_annuli N hN
  refine ⟨C,by linarith,?_⟩
  intro T A hT hA u p hsol hcrit t ht s hs x
  have hA' : 0 < A := by linarith
  have ht' : 0 < t := ht.1
  have hst : s ≤ T := hs.2.trans ht.2
  have hs' : 0 < s := by linarith [hs.1]
  let K := (M A)^d
  have hm' : 2 ≤ M A := by
    unfold M
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1/a*A^3)).trans
      (le_add_of_nonneg_right (by positivity))
  have hk : A ≤ K := by
    calc
      _ = (A^(1/d))^d := by rw [← rpow_mul hA'.le, one_div_mul_cancel hd.ne',rpow_one]
      _ ≤ _ := rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity)) hd.le
  obtain ⟨hi,hb⟩ := hcrit s ⟨hs'.le,hst⟩
  have hr := sqrt_pos.2 hs'
  have hit : K * (√s * ‖u s x‖) ≤ doubleExp C A := by
    apply H (u s) univ x _ _ μ A hr hA hk (hK _ hA).2 hμ hu' hi hb
    intro r hr' hrs hhigh
    refine ⟨subset_univ _,?_⟩
    have hsq : r^2 ≤ s := by nlinarith [sq_sqrt hs'.le]
    have hsc := sc u p _ (Icc (-1) 0) hsol ordConnected_Icc ordConnected_Icc
      (by rw [interior_Icc]; exact nonempty_Ioo.mpr (by norm_num)) x s r hr' (by
        intro θ hθ
        constructor
        · linarith [mul_le_mul_of_nonneg_left hθ.1 (sq_nonneg r)]
        · linarith [mul_le_mul_of_nonneg_left hθ.2 (sq_nonneg r)])
    have htail : tailEnergy (rescale u x s r (-1)) a ≤ M A := by
      have hsm : Continuous (rescale u x s r (-1)) :=
        hsc.velocity.continuousOn.comp_continuous
          (show Continuous (fun y : Space => ((-1:ℝ),y)) by fun_prop)
          (fun _ => ⟨by norm_num,trivial⟩)
      have hcrit' := hcrit (s + r^2 * (-1)) ⟨by linarith,by nlinarith⟩
      refine (tail_of_cube ha hsm.measurable (dilate_integrable x hr' hcrit'.1)).trans ?_
      unfold rescale
      rw [dilate_cube _ _ hr']
      apply le_trans (div_le_div_of_nonneg_right hcrit'.2 ha.le)
      unfold M
      rw [div_eq_mul_one_div]
      linarith [rpow_pos_of_pos hA' (1/d)]
    have hscale₀ : μ < ‖rescale u x s r 0 0‖ := by
      simpa [rescale,norm_dilate _ _ hr'] using hhigh
    obtain ⟨_,_,_,_,_,henergy⟩ := han _ hm' _ _ hsc htail hscale₀
    change exp (-K) ≤ energy (dilate (u (s+r^2*0)) x r) (annulus 0 1 K) at henergy
    rw [mul_zero,add_zero,scaled_annulus _ _ hr',one_mul,le_div_iff₀ hr',mul_comm] at henergy
    exact henergy
  have hsmall : √t ≤ 2*√s := by
    nlinarith [sq_sqrt ht'.le,sq_sqrt hs'.le,sqrt_nonneg t,sqrt_nonneg s,hs.1]
  have hab : 0 ≤ doubleExp C A := by unfold doubleExp; positivity
  calc
    _ ≤ 2*√s * ‖u s x‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    _ ≤ K * (√s * ‖u s x‖) := by rw [mul_assoc]; gcongr; linarith
    _ ≤ doubleExp C A := hit
    _ ≤ 4*doubleExp C A := by linarith

/-- Theorem 5.1 reduced to the exceptional-cube and derivative lemmas
and the listed outside inputs. -/
theorem global_of_epoch (epochs : EpochTheorem) (hd : InteriorEstimate) (tao : Tao41)
    (tao' : Tao43) (ext : SmoothExtension) (cut : SmoothCutoffs)
    (law : VorticityEquation) (sc : ClassicalScaling) : GlobalBound := by
  obtain ⟨_,_,_,ha,hm,hm',_,h,_⟩ := annular_of_epoch epochs tao tao' ext cut law
  exact global_of_late (late_of_annular sc ha hm hm' h) hd

end CriticalFlow
