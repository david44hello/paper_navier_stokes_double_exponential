-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- Energy of at least c r on every selected ball, with a total budget r H,
bounds the number needed to cover the original set. -/
theorem cover_by_charged_balls {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} {ν : Measure X} {c r H D : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hH : 0 ≤ H) (_hD : 0 ≤ D) (htot : ν univ ≤ ENNReal.ofReal (r * H))
    (hcharge : ∀ x ∈ S, ∃ y : X, dist x y ≤ D * r ∧
      ENNReal.ofReal (c * r) ≤ ν (ball y (2 * r))) :
    ∃ s : Finset X, (s.card : ℝ) * c ≤ H ∧
      ∀ x ∈ S, ∃ y ∈ s, dist x y < (D + 8) * r := by
  classical
  let T := {y : X | ENNReal.ofReal (c*r) ≤ ν (ball y (2*r))}
  obtain ⟨U,hUT,hpair,hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball T id (fun _ => 2*r)
      (2*r) (by intros; exact le_rfl) 4 (by norm_num)
  have hfin (F : Finset X) (hF : ↑F ⊆ U) : (F.card : ℝ)*c ≤ H := by
    have hmass : ENNReal.ofReal ((F.card : ℝ)*(c*r)) ≤ ENNReal.ofReal (r*H) := by
      calc
        _ = ∑ _i ∈ F, ENNReal.ofReal (c*r) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          simp
        _ ≤ ∑ y ∈ F, ν (ball y (2*r)) :=
          Finset.sum_le_sum fun y hy => hUT (hF hy)
        _ = ν (⋃ y ∈ F, ball y (2*r)) := by
          exact (measure_biUnion_finset (hpair.subset hF) (fun _ _ => measurableSet_ball)).symm
        _ ≤ _ := le_trans (measure_mono (subset_univ _)) htot
    have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ r*H)).mp hmass
    apply le_of_mul_le_mul_right _ hr
    linarith
  have hu : U.Finite := by
    by_contra h
    obtain ⟨n,hn⟩ := exists_nat_gt (H/c)
    obtain ⟨F,hF,hcard⟩ := Set.Infinite.exists_subset_card_eq h n
    have hk := hfin F hF
    rw [hcard] at hk
    exact ((div_lt_iff₀ hc).mp hn).not_ge hk
  refine ⟨hu.toFinset, hfin _ (by simp), ?_⟩
  intro x hx
  obtain ⟨z,hxz,hz⟩ := hcharge x hx
  obtain ⟨y,hy,hyz⟩ := hcov z hz
  have hzy : dist z y < 4*(2*r) := hyz (mem_ball_self (by positivity))
  exact ⟨y,hu.mem_toFinset.mpr hy,by linarith [dist_triangle x z y]⟩

end CriticalFlow
