-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.LayerP
public import CriticalFlow.ShellCharge

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

def layerCost (a p : ℝ) := p/(p-2)*(a/2)^(2-p)

theorem layerCost_pos {a p : ℝ} (ha : 0 < a) (hp : 2 < p) : 0 < layerCost a p := by
  exact mul_pos (div_pos (by linarith) (by linarith)) (rpow_pos_of_pos (by positivity) _)

theorem tail_le_weakPower {u : Velocity} {T a r p : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hp : 2 < p) (hv : Measurable (u (T-r^2))) :
    ENNReal.ofReal (tail u T a r) ≤ ENNReal.ofReal (layerCost a p) *
      (ENNReal.ofReal (r^(p-3)) * weakPower (u (T-r^2)) p) := by
  let v := u (T-r^2)
  have hc := layerCost_pos ha hp
  by_cases h : weakPower v p = ⊤
  · rw [show weakPower (u (T-r^2)) p = ⊤ from h,ENNReal.mul_top (by positivity),
      ENNReal.mul_top (by positivity)]
    exact le_top
  let M := (weakPower v p).toReal
  have hm : 0 ≤ M := ENNReal.toReal_nonneg
  have ht : ∀ t : ℝ, 0 < t → volume {x | t < ‖v x‖} ≤ ENNReal.ofReal (M/t^p) := by
    intro t hpos
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
      (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      show ENNReal.ofReal M = weakPower v p from ENNReal.ofReal_toReal h]
    exact le_iSup_of_le t (le_iSup_of_le hpos le_rfl)
  let b := a/(2*r)
  have hb : 0 < b := by unfold b; positivity
  let S := {x | b < ‖v x‖}
  have hpd : 0 < p/(p-2) := div_pos (by linarith) (by linarith)
  have he : ENNReal.ofReal (energy v S) ≤ ENNReal.ofReal (p/(p-2)*b^(2-p)*M) := by
    by_cases hi : IntegrableOn (fun x => ‖v x‖^2) S volume
    · unfold energy
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
      exact tail_moment_p volume hv.norm (fun _ => norm_nonneg _) hm hb hp ht
    · unfold energy
      rw [integral_undef hi,ENNReal.ofReal_zero]
      exact bot_le
  have hk := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ p/(p-2)*b^(2-p)*M)).mp he
  have hreal : tail u T a r ≤ layerCost a p * (r^(p-3)*M) := by
    calc
      _ = energy v S / r := rfl
      _ ≤ p/(p-2)*b^(2-p)*M / r := by gcongr
      _ = _ := by
        rw [show b = (a/2)*r⁻¹ by unfold b; field_simp,mul_rpow (by positivity) (by positivity),
          ← rpow_neg_one r,← rpow_mul hr.le, show (-1:ℝ)*(2-p) = p-3+1 by ring,
          rpow_add_one hr.ne']
        unfold layerCost
        field_simp
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul (by positivity),
    show ENNReal.ofReal M = weakPower v p from ENNReal.ofReal_toReal h]

theorem count_weak_power (sc : ClassicalScaling) {a : ℝ} (ha : 0 < a) (hc : UnitCharge a)
    {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (q : Pressure),
      ClassicalFlow u q (Ico 0 T) → ∀ F : Finset Space, ↑F ⊆ singularSet u T →
        (F.card : ℝ≥0∞) ≤ ENNReal.ofReal C *
          liminf (fun r => ENNReal.ofReal (r^(p-3))*weakPower (u (T-r^2)) p) (𝓝[>] 0) := by
  obtain ⟨C,_,hC,_,H⟩ := count_of_unit sc ha hc
  have hcost := layerCost_pos ha hp
  refine ⟨C * layerCost a p,by positivity,?_⟩
  intro T ht u q hu F hf
  apply ((H T ht u q hu).2.1 F hf).trans
  rw [ENNReal.ofReal_mul hC.le,mul_assoc]
  apply mul_le_mul_right
  let L := ENNReal.ofReal (layerCost a p)
  let J := fun r => ENNReal.ofReal (r^(p-3))*weakPower (u (T-r^2)) p
  have e : ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (tail u T a r) ≤ L*J r := by
    filter_upwards [Ioo_mem_nhdsGT (sqrt_pos.mpr ht)] with r hr
    have hm : T-r^2 ∈ Ico 0 T := by constructor <;> nlinarith [hr.1,hr.2,sq_sqrt ht.le]
    exact tail_le_weakPower ha hr.1 hp (hu.smooth_at hm).continuous.measurable
  have hb := ENNReal.liminf_mul_le (f := 𝓝[>] (0:ℝ)) (u := fun _ => L) (v := J)
    (Or.inl (by rw [limsup_const]; unfold L; positivity)) (Or.inl (by simp [L]))
  rw [limsup_const] at hb
  exact (liminf_le_liminf e).trans hb

end CriticalFlow
