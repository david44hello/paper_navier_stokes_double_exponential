-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Curl

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

theorem curl_smooth {v : Space → Space} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (curl v) := by
  have hd (i j : Fin 3) : ContDiff ℝ ∞ (fun x => dx v i x j) := by
    have h := smooth_dx hv i
    rw [contDiff_piLp] at h
    exact h j
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> exact (hd _ _).sub (hd _ _)

namespace CurlGreen

def term (u v : Space → Space) (i j k : Fin 3) (x : Space) :=
  u x i * dx v j x k

variable {u v : Space → Space}

theorem coord_sm (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => u x i) := by rw [contDiff_piLp] at hu; exact hu i

theorem coord_supp (hs : HasCompactSupport u) (i : Fin 3) :
    HasCompactSupport (fun x => u x i) := by
  rw [hasCompactSupport_iff_eventuallyEq] at *
  filter_upwards [hs] with x hx
  simp [hx]

theorem term_integrable (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport u ∨ HasCompactSupport v) (i j k : Fin 3) :
    Integrable (term u v i j k) volume := by
  rcases hs with h|h
  · exact mul_integrable (coord_sm hu i) (coord_sm (smooth_dx hv j) k) (coord_supp h i)
  have h' := mul_integrable (coord_sm (smooth_dx hv j) k) (coord_sm hu i)
    (coord_supp (compact_dx h j) k)
  unfold term
  simpa only [mul_comm] using h'

theorem term_swap (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport u) (i j k : Fin 3) :
    (∫ x, term u v i j k x) = -∫ x, term v u k j i x := by
  have h := partial_ibp (coord_sm hu i) (coord_sm hv k) (coord_supp hs i) j
  simp_rw [fun x => coord_deriv (hv.differentiable (by simp) x) k j,
    fun x => coord_deriv (hu.differentiable (by simp) x) i j,
    mul_comm (dx u j _ i)] at h
  exact h

theorem expand (u v : Space → Space) (x : Space) :
    inner ℝ (u x) (curl v x) =
      (term u v 0 1 2 x - term u v 0 2 1 x) +
      (term u v 1 2 0 x - term u v 1 0 2 x) +
      (term u v 2 0 1 x - term u v 2 1 0 x) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ,term,curl]
  ring

theorem six (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport u ∨ HasCompactSupport v) :
    (∫ x, inner ℝ (u x) (curl v x)) =
      ((∫ x, term u v 0 1 2 x) - ∫ x, term u v 0 2 1 x) +
      ((∫ x, term u v 1 2 0 x) - ∫ x, term u v 1 0 2 x) +
      ((∫ x, term u v 2 0 1 x) - ∫ x, term u v 2 1 0 x) := by
  have h := term_integrable hu hv hs
  have hd (i j k) : Integrable (fun x => term u v i j k x - term u v i k j x) volume := by
    simpa only [Pi.sub_def] using (h i j k).sub (h i k j)
  have ha : Integrable (fun x => (term u v 0 1 2 x - term u v 0 2 1 x) +
      (term u v 1 2 0 x - term u v 1 0 2 x)) volume := by
    simpa only [Pi.add_def] using (hd 0 1 2).add (hd 1 2 0)
  simp_rw [expand]
  rw [integral_add ha (hd 2 0 1),integral_add (hd 0 1 2) (hd 1 2 0),
    integral_sub (h 0 1 2) (h 0 2 1),integral_sub (h 1 2 0) (h 1 0 2),
    integral_sub (h 2 0 1) (h 2 1 0)]

/-- The curl is self-adjoint in the real integral pairing when one test
field is compactly supported and both fields are smooth. -/
theorem pairing (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport u) :
    (∫ x, inner ℝ (u x) (curl v x)) = ∫ x, inner ℝ (v x) (curl u x) := by
  rw [six hu hv (Or.inl hs),six hv hu (Or.inr hs)]
  simp_rw [term_swap hu hv hs]
  ring

end CurlGreen
end CriticalFlow
