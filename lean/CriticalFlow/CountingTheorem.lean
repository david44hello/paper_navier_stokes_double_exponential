-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.PressureRow
public import CriticalFlow.Solenoidal
public import CriticalFlow.Split

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Counting

open Truncation

/-- The truncation used at the lower threshold in the counting argument. -/
theorem truncate_initial {u : Velocity} {p : Pressure} {I : Set ℝ}
    (hu : ClassicalFlow u p I) (ht : -1 ∈ I) {a : ℝ} (ha : 0 < a) :
    SolenoidalTruncationData (u (-1)) (solenoidalTrunc (u (-1)) a) a C_trunc := by
  obtain ⟨hm,hd,h₂,hb,he⟩ := solenoidal_truncation_spec (hu.smooth_at ht)
    (hu.l2_at ht) (fun x => hu.solenoidal (-1) ht x trivial) ha
  exact ⟨hm,h₂,hb,hd,he⟩

/-- The threshold is a/2. The same constant controls the small velocity
and the five-thirds power of the energy budget. -/
theorem tail_splitting (mild : MildContraction)
    (test : IncompressibleEnergyTesting) (sob : Sobolev3D) : TailSplitting := by
  obtain ⟨b,C,hb,hc,H⟩ := mild_splitting_open_top mild test sob C_trunc C_trunc_pos
  have htr := C_trunc_pos
  let D := 1 + C + C_trunc
  have hd : 1 ≤ D := by unfold D; linarith
  have hc' : C ≤ D^(5/3:ℝ) := by
    have hl := rpow_le_rpow_of_exponent_le hd (by norm_num : (1:ℝ) ≤ 5/3)
    rw [rpow_one] at hl
    exact le_trans (by unfold D; linarith) hl
  refine ⟨D,2*b,hd,by positivity,?_⟩
  intro a ha ha' u p hu
  have ht : (-1:ℝ) ∈ Ico (-1:ℝ) 0 := by simp
  obtain ⟨v,q,hv,_,hbound,_,_,_,_,hi,hcost,_⟩ :=
    H (a/2) u p _ (half_pos ha) (by linarith) hu (truncate_initial hu ht (half_pos ha))
  refine ⟨v,hv.velocity.continuousOn.mono
    (fun _ hz => ⟨⟨hz.1.1,hz.1.2.le⟩,trivial⟩),?_,hi,?_⟩
  · intro z hz
    exact (hbound _ ⟨hz.1.1,hz.1.2.le⟩ z.2).trans
      (by unfold D; linarith [mul_pos hc ha])
  · rw [mul_rpow (zero_le_one.trans hd) (tail_nn u a)]
    exact hcost.trans (mul_le_mul_of_nonneg_right hc' (rpow_nonneg (tail_nn u a) _))

theorem shell_theorem (h : CountInputs) : ShellEnergy :=
  shell_energy h.calculus h.cutoff h.norms h.interpolation h.holder
    (tail_splitting h.mild h.energyTest h.sobolev)
    (pressure_row h.riesz h.centeredHolder h.minkowski)

theorem unit_charge (h : CountInputs) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → UnitCharge a :=
  charge_from_shell h.regularity (shell_theorem h)

/-- Proposition 7.1, including the shrinking cover and both liminf
inequalities. The absolute threshold may be decreased. -/
theorem singular_count (h : CountInputs) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → SingularCount a :=
  counting_of_shell h.regularity h.scaling (shell_theorem h)

end Counting
end CriticalFlow
