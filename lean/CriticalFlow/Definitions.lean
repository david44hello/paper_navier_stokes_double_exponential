-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! # The incompressible equations and the quantities measured in the estimates -/

/-- A uniform positive lower bound for the logarithmic proportion at small scales. -/
def denseTails (H : ℝ → ℝ) (r₀ L : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    c * Real.log (r₀/ρ) ≤ ∫ r in Icc ρ r₀, {s | H s ≤ L}.indicator (fun s => s⁻¹) r

end CriticalFlow
