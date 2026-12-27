-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Threshold

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Counting

def initialTail (u : Velocity) (a : ℝ) := tailEnergy (u (-1)) (a/2)
def siteCharge (u : Velocity) (a : ℝ) (k : Site) :=
  energy (u (-1)) (ball (point k) 2 ∩ {x | a/2 < ‖u (-1) x‖})

/-- The two estimates in the local energy argument, before absorption
and the first-exit argument. The continuous function can be extended
constantly outside the compact interval. -/
def SmallEnergyData (u : Velocity) (p : Pressure) (t C γ : ℝ) : Prop :=
  ∃ E h : ℝ → ℝ, ContDiffOn ℝ ∞ h (Ioo (-1) 0) ∧ Continuous E ∧
    (∀ x ∈ Icc (-1) t, 0 ≤ E x) ∧ E (-1) ≤ C*γ ∧
    (∀ x ∈ Icc (-1) t, E x ≤ C * (γ + (∫ y in (-1 : ℝ)..x, E y) +
      (E x + γ)^(3/2 : ℝ))) ∧
    normalizedTest u p t h ≤ rate C (E t + γ)

/-- Internal proof obligation from Section 7. The profile g is to be
constructed from the mild splitting. The last implication requires the
local pressure and energy estimates, not just the small shell. -/
def ShellEnergy : Prop :=
  ∃ C a₀ Q : ℝ, 1 ≤ C ∧ 0 < a₀ ∧ 0 < Q ∧
  ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (u : Velocity) (p : Pressure),
  ClassicalFlow u p (Ico (-1) 0) →
  ∃ g : Site → ℝ, (∀ k, 0 ≤ g k) ∧
    (∀ F : Finset Site, ∑ k ∈ F, (g k)^(5/3 : ℝ) ≤ (Q*initialTail u a)^(5/3 : ℝ)) ∧
    ∀ R ε : ℝ, 20 ≤ R → 0 < ε → ε ≤ 1 →
      (∀ l, |‖point l‖-R| ≤ 10 → pressureSum g l ≤ ε) →
      (∀ k, ‖point k‖ ≤ R → siteCharge u a k < ε) →
      ∀ t ∈ Ioo (-1/2 : ℝ) 0, SmallEnergyData u p t C (ε+a^2)

private theorem radius_bound {Q W ε : ℝ} (hq : 0 < Q) (hw : 0 < W) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ H : ℝ, 0 ≤ H →
      20 + 21 * ((W^((5/3:ℝ)-1) * (W*(Q*H)^(5/3:ℝ))) / ε^(5/3:ℝ)) ≤
        D * (1+H^(5/3:ℝ)) := by
  let B := 21 * ((W^((5/3:ℝ)-1) * (W*Q^(5/3:ℝ))) / ε^(5/3:ℝ))
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨20+B,by positivity,?_⟩
  intro H hH
  rw [mul_rpow hq.le hH]
  calc
    _ = 20+B*H^(5/3:ℝ) := by unfold B; ring
    _ ≤ _ := by linarith [rpow_nonneg hH (5/3:ℝ)]

/-- Choose one absolute pair of tail and charging thresholds. A low
shell and absence of a charge inside it contradict earlier-time regularity. -/
theorem charge_from_shell (js : JiaSverak21) (localEnergy : ShellEnergy) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → UnitCharge a := by
  obtain ⟨C,b,Q,hC,hb,hq,H⟩ := localEnergy
  obtain ⟨γ₀,hγ₀,hfail⟩ := earlier_obstruction js hC
  obtain ⟨W,hw,hw'⟩ := kernel_bound
  let ε := min (γ₀/2) 1
  have he : 0 < ε := lt_min (by positivity) one_pos
  have he' : ε ≤ 1 := min_le_right _ _
  have he'' : ε ≤ γ₀/2 := min_le_left _ _
  obtain ⟨D,hD,hr⟩ := radius_bound hq hw he
  refine ⟨min b ε,lt_min hb he,?_⟩
  intro a ha ha'
  have hb' : a ≤ b := (le_min_iff.mp ha').1
  have hae : a ≤ ε := (le_min_iff.mp ha').2
  have hsmall : ε + a^2 ≤ γ₀ := by nlinarith
  refine ⟨ε,D,he,hD,?_⟩
  intro u p hu hs
  obtain ⟨g,hg,hbudget,hl⟩ := H a ha hb' u p hu
  have hpos : 0 ≤ initialTail u a := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨R,hr₁,hr₂,hg'⟩ := good_shell (by norm_num : 1 ≤ (5/3:ℝ))
    (mul_nonneg hq.le hpos) he hw hg hbudget hw'
  have hsite : ∃ k : Site, ‖point k‖ ≤ R ∧ ε ≤ siteCharge u a k := by
    by_contra! hnone
    obtain ⟨t,ht,ht'⟩ := hfail u p hu hs
    obtain ⟨E,h,hh,hcont,h₁,h₂,h₃,h₄⟩ := hl R ε hr₁ he he' hg' hnone t ht
    exact (ht' E h _ hh (by positivity) hsmall hcont h₁ h₂ h₃).not_ge h₄
  obtain ⟨k,hk,hcharge⟩ := hsite
  exact ⟨k,hk.trans (hr₂.trans (hr _ hpos)),hcharge⟩

end Counting

/-- Counting and the lower limits given the internal shell energy step. -/
theorem counting_of_shell (js : JiaSverak21) (sc : ClassicalScaling)
    (h : Counting.ShellEnergy) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → SingularCount a := by
  obtain ⟨a₀,ha₀,H⟩ := Counting.charge_from_shell js h
  exact ⟨a₀,ha₀,fun a ha ha' => count_of_unit sc ha (H a ha ha')⟩

end CriticalFlow
