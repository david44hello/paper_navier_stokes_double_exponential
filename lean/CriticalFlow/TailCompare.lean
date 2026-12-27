-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.WeakTail
public import CriticalFlow.Claims

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

theorem tail_nonneg (u : Velocity) (T a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ tail u T a r :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) hr

theorem tail_le_weakCube {u : Velocity} {T a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hv : Measurable (u (T-r^2))) :
    ENNReal.ofReal (tail u T a r) ≤ ENNReal.ofReal (6/a) * weakCube (u (T-r^2)) := by
  let v := u (T-r^2)
  by_cases h : weakCube v = ⊤
  · rw [show weakCube (u (T-r^2)) = ⊤ from h, ENNReal.mul_top (by positivity)]
    exact le_top
  let M := (weakCube v).toReal
  have hm : 0 ≤ M := ENNReal.toReal_nonneg
  have ht : ∀ t : ℝ, 0 < t → volume {x | t < ‖v x‖} ≤ ENNReal.ofReal (M / t^3) := by
    intro t ht
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
      (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      show ENNReal.ofReal M = weakCube v from ENNReal.ofReal_toReal h]
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  let b := a/(2*r)
  have hb : 0 < b := by unfold b; positivity
  let S := {x | b < ‖v x‖}
  have he : ENNReal.ofReal (energy v S) ≤ ENNReal.ofReal (3*M/b) := by
    by_cases hi : IntegrableOn (fun x => ‖v x‖^2) S volume
    · unfold energy
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
      exact weak_tail_bound volume hv.norm (fun _ => norm_nonneg _) hm hb ht
    · unfold energy
      rw [integral_undef hi, ENNReal.ofReal_zero]
      exact bot_le
  have hk := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 3*M/b)).mp he
  have hreal : tail u T a r ≤ 6/a * M := by
    calc
      _ = energy v S / r := rfl
      _ ≤ 3*M/b/r := by gcongr
      _ = _ := by unfold b; field_simp; ring
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ENNReal.ofReal_mul (by positivity), show ENNReal.ofReal M = weakCube v from
    ENNReal.ofReal_toReal h]

/-- Radius and time limits are related in the direction needed for counting
by substituting r = √(T-s). The limits take values in the extended half line. -/
theorem tail_liminf_le {u : Velocity} {p : Pressure} {T a : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hu : ClassicalFlow u p (Ico 0 T)) :
    liminf (fun r => ENNReal.ofReal (tail u T a r)) (𝓝[>] 0) ≤
      ENNReal.ofReal (6/a) * liminf (fun s => weakCube (u s)) (𝓝[<] T) := by
  let R := fun s : ℝ => Real.sqrt (T-s)
  have hR : Tendsto R (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto id (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
      simpa [R] using ((tendsto_const_nhds (x := T)).sub ht).sqrt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.sqrt_pos.2 (sub_pos.2 hs)
  let B := ENNReal.ofReal (6/a)
  have hB : B ≠ 0 := by unfold B; positivity
  have e : ∀ᶠ s in 𝓝[<] T,
      ENNReal.ofReal (tail u T a (R s)) ≤ B * weakCube (u s) := by
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    have heq : T - (R s)^2 = s := by
      unfold R
      rw [Real.sq_sqrt (sub_nonneg.mpr hs.2.le)]
      ring
    have hm : Measurable (u s) := by
      have h' : Continuous (fun x : Space => (s,x)) := by fun_prop
      have hc := hu.velocity.continuousOn.comp_continuous h'
        (fun _ => ⟨⟨hs.1.le,hs.2⟩,trivial⟩)
      exact hc.measurable
    have hh := tail_le_weakCube (u := u) (T := T) (r := R s) ha
      (Real.sqrt_pos.2 (sub_pos.2 hs.2)) (by rwa [heq])
    rwa [heq] at hh
  refine (hR.liminf_le_liminf_comp (u := fun r => ENNReal.ofReal (tail u T a r))).trans ?_
  have hb := ENNReal.liminf_mul_le (f := 𝓝[<] T)
    (u := fun _ => B) (v := fun s => weakCube (u s))
    (Or.inl (by simpa using hB)) (Or.inl (by simp [B]))
  rw [limsup_const] at hb
  exact (liminf_le_liminf e).trans hb

end CriticalFlow
