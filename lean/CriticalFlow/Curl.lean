-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Cutoff

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

@[simp] theorem direction_norm (i : Fin 3) : ‖direction i‖ = 1 := by
  simp [direction,EuclideanSpace.single]

theorem component_le (x : Space) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

theorem coord_deriv {f : Space → Space} {x : Space} (hf : DifferentiableAt ℝ f x)
    (j i : Fin 3) : dx (fun y => f y j) i x = dx f i x j := by
  have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f x) j).comp x hf.hasFDerivAt
  exact DFunLike.congr_fun h.fderiv (direction i)

theorem dx_norm (f : Space → Space) (x : Space) (i : Fin 3) :
    ‖dx f i x‖ ≤ ‖fderiv ℝ f x‖ := by
  simpa [dx] using (fderiv ℝ f x).le_opNorm (direction i)

theorem dx₂_norm {f : Space → Space} {x : Space}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i j : Fin 3) :
    ‖dx (dx f i) j x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h : dx (dx f i) j x = fderiv ℝ (fderiv ℝ f) x (direction j) (direction i) := by
    unfold dx
    rw [fderiv_clm_apply hf (differentiableAt_const (direction i))]
    simp
  rw [h,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
  have h₁ := (fderiv ℝ (fderiv ℝ f) x (direction j)).le_opNorm (direction i)
  have h₂ := (fderiv ℝ (fderiv ℝ f) x).le_opNorm (direction j)
  simp only [direction_norm,mul_one] at h₁ h₂
  exact h₁.trans h₂

theorem norm_by_components {x : Space} {M : ℝ} (hm : 0 ≤ M) (h : ∀ i, |x i| ≤ M) :
    ‖x‖ ≤ 2*M := by
  rw [EuclideanSpace.norm_eq,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, M^2 := by
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [Real.norm_eq_abs] using h i) 2
    _ ≤ _ := by simp; nlinarith

theorem curl_norm (f : Space → Space) (x : Space) :
    ‖curl f x‖ ≤ 4 * √(gradSq f x) := by
  have h (i j k l : Fin 3) : |dx f i x j - dx f k x l| ≤ 2*√(gradSq f x) := by
    linarith [abs_sub (dx f i x j) (dx f k x l),component_le (dx f i x) j,
      component_le (dx f k x) l,dx_le_grad f i x,dx_le_grad f k x]
  rw [show 4 * √(gradSq f x) = 2 * (2*√(gradSq f x)) by ring]
  apply norm_by_components (by positivity)
  intro i
  fin_cases i <;> exact h _ _ _ _

theorem curl_grad_norm {f : Space → Space} {x : Space}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    √(gradSq (curl f) x) ≤ 8 * ‖iteratedFDeriv ℝ 2 f x‖ := by
  let M := ‖iteratedFDeriv ℝ 2 f x‖
  have hd (i : Fin 3) : DifferentiableAt ℝ (dx f i) x := hf.clm_apply (differentiableAt_const _)
  have hd' (i j : Fin 3) : DifferentiableAt ℝ (fun y => dx f i y j) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (dx f i x) j).differentiableAt.comp x (hd i)
  have hc : DifferentiableAt ℝ (curl f) x := by
    rw [differentiableAt_piLp]
    intro i
    fin_cases i <;> exact (hd' _ _).sub (hd' _ _)
  have h (i j k l m : Fin 3) :
      |dx (fun y => dx f j y k - dx f l y m) i x| ≤ 2*M := by
    have he : dx (fun y => dx f j y k - dx f l y m) i x =
        dx (dx f j) i x k - dx (dx f l) i x m := by
      rw [← coord_deriv (hd j),← coord_deriv (hd l)]
      change fderiv ℝ _ x (direction i) = _
      rw [fderiv_fun_sub (hd' j k) (hd' l m)]
      rfl
    rw [he]
    unfold M
    linarith [abs_sub (dx (dx f j) i x k) (dx (dx f l) i x m),
      component_le (dx (dx f j) i x) k,component_le (dx (dx f l) i x) m,
      dx₂_norm hf j i,dx₂_norm hf l i]
  have hb (i : Fin 3) : ‖dx (curl f) i x‖ ≤ 4*M := by
    rw [show 4*M = 2*(2*M) by ring]
    apply norm_by_components (by unfold M; positivity)
    intro j
    rw [← coord_deriv hc]
    fin_cases j <;> exact h i _ _ _ _
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (4*M)^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
    _ ≤ (8*M)^2 := by simp; nlinarith

end CriticalFlow
