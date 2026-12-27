-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Definitions

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- Every spatially and temporally constant flow solves the local equations. -/
theorem uniform_solution (v : Space) (q : ℝ) (Ω : Set Space) (I : Set ℝ) :
    Solution (fun _ _ => v) (fun _ _ => q) Ω I where
  velocity := contDiffOn_const
  pressure := contDiffOn_const
  solenoidal := by intros; simp [divV, dx]
  momentum := by
    intros
    have hu (i : Fin 3) : dx (fun _ => v) i = fun _ => 0 := by funext; simp [dx]
    have hp (i : Fin 3) : dx (fun _ => q) i = fun _ => 0 := by funext; simp [dx]
    have hL (x : Space) : lap (fun _ => v) x = 0 := by
      unfold lap
      simp only [hu]
      simp [dx]
    ext i
    simp [hL, grad, hp]

/-- A nonzero solution on the full cylinder with an actual finite critical norm.
The pressure constant is arbitrary, independent of the chosen bound. -/
theorem local_example (v : Space) (hv : v ≠ 0) (x : Space) (t : ℝ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ q : ℝ,
      localFlow (fun _ _ => v) (fun _ _ => q) x t 1 ∧
      critical (fun _ _ => v) (ball x (4*1)) (Icc (t-4*1^2) t) A ∧
      0 < ‖v‖ := by
  let A := max 2 (cubeMass (fun _ => v) (ball x (4*1)))
  have hA : 2 ≤ A := le_max_left _ _
  refine ⟨A, hA, fun q => ⟨?_, ?_, norm_pos_iff.mpr hv⟩⟩
  · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
      uniform_solution v q _ _⟩
  intro s hs
  refine ⟨integrableOn_const (hs := measure_ball_lt_top.ne), ?_⟩
  exact (le_max_right _ _).trans (le_self_pow₀ (by linarith : 1 ≤ A) (by decide : (3 : ℕ) ≠ 0))

private theorem zero_norm_aux {E : Type} [NormedAddCommGroup E] :
    eLpNorm (fun _ : Space => (0 : E)) 2 volume = 0 := by
  change eLpNorm (0 : Space → E) 2 volume = 0
  exact eLpNorm_zero

/-- The rest solution has uniform finite energy at all derivative orders. -/
theorem rest_solution (I : Set ℝ) : ClassicalFlow (fun _ _ => 0) (fun _ _ => 0) I where
  toSolution := uniform_solution 0 0 _ _
  u_energy := by
    intro J _ _ j
    refine ⟨0, fun t _ => ?_⟩
    simp [Function.uncurry_def]
    exact zero_norm_aux (E := (ℝ × Space) [×j]→L[ℝ] Space)
  p_energy := by
    intro J _ _ j
    refine ⟨0, fun t _ => ?_⟩
    simp [Function.uncurry_def]
    exact zero_norm_aux (E := (ℝ × Space) [×j]→L[ℝ] ℝ)

end CriticalFlow
