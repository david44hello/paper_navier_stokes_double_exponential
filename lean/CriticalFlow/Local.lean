-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Bounds

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- The open concentration step in the interior argument, before summing.
The length ℓ is the fixed cylinder scale. The smaller scale r can vary.
Both the loss K and the reciprocal of the first permitted relative scale
are bounded by A^N. -/
def InteriorConcentration : Prop :=
  ∃ N μ : ℝ, 1 ≤ N ∧ 0 < μ ∧ μ ≤ 1 ∧
    ∀ A : ℝ, 2 ≤ A → ∃ K : ℝ, A ≤ K ∧ K ≤ A^N ∧
    ∀ ℓ : ℝ, 0 < ℓ → ∀ (u : Velocity) (p : Pressure) (x : Space) (t : ℝ),
    localFlow u p x t ℓ → critical u (ball x (4*ℓ)) (Icc (t-4*ℓ^2) t) A →
    ∀ s ∈ Icc (t-ℓ^2) t, ∀ y ∈ ball x ℓ, ∀ r : ℝ, 0 < r → r ≤ ℓ/K →
    r * ‖u s y‖ > μ → r * Real.exp (-K) ≤ energy (u s) (annulus y r (K*r))

/-- The summation part of Theorem 6.1 from uniform interior concentration. -/
theorem local_of_concentration (hc : InteriorConcentration) : LocalBound := by
  obtain ⟨N,μ,hN,hμ,hμ',h⟩ := hc
  obtain ⟨C,hC,hbound⟩ := double_exp_from_annuli N hN
  refine ⟨C, by linarith, ?_⟩
  intro ℓ A hℓ hA u p x t hu ha s hs y hy
  obtain ⟨K,hK,hKN,he⟩ := h A hA
  have hk : 0 < K := by linarith
  obtain ⟨hi,hm⟩ := ha s ⟨by nlinarith [hs.1, sq_nonneg ℓ],hs.2⟩
  have hmul : K * (ℓ/K * ‖u s y‖) = ℓ * ‖u s y‖ := by field_simp
  rw [← hmul]
  apply hbound (u s) _ y _ K μ A (by positivity) hA hK hKN hμ hμ' hi hm
  intro r hr hr' hlarge
  refine ⟨?_, he ℓ hℓ u p x t hu ha s hs y hy r hr hr' hlarge⟩
  intro z hz
  have hzy : dist z y < K*r := hz.2
  have hry : r*K ≤ ℓ := (le_div_iff₀ hk).mp hr'
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle z y x]

/-- Both headline velocity estimates, conditional on the two stated internal results. -/
theorem bounds_of_concentration (hc : InteriorConcentration) (hd : InteriorEstimate) :
    GlobalBound ∧ LocalBound := by
  have h := local_of_concentration hc
  exact ⟨global_of_local h hd, h⟩

end CriticalFlow
