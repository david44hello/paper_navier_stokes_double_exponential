-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Support

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Slab

theorem smooth_g (S a : ℝ) : ContDiff ℝ ∞ (Function.uncurry (g S a)) := by
  unfold Function.uncurry g h
  fun_prop

def bulk (S a : ℝ) (w : Velocity) : Pressure := fun t x =>
  W S a t x / 4 * ‖w t x‖^2 * Real.exp (g S a t x)

theorem finite_bulk {w : Velocity} (S a : ℝ) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hc : HasCompactSupport (Function.uncurry w)) : FiniteIntegral S (bulk S a w) := by
  have hy : Continuous (fun z : ℝ × Space => W S a z.1 z.2 / 4) := by
    unfold W h
    fun_prop
  refine finite_of_compact (f := bulk S a w) ?_ ?_
  · exact ((hy.mul (hw.continuous.norm.pow 2)).mul (smooth_g S a).exp.continuous)
  rw [hasCompactSupport_iff_eventuallyEq]
  filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hc] with z hz
  have : w z.1 z.2 = 0 := hz
  simp [Function.uncurry_def,bulk,this]

theorem outside {w : Velocity} {a : ℝ} (hc : ∀ t, Function.support (w t) ⊆ box a)
    {x : Space} (hx : x ∉ envelope a) (t : ℝ) :
    w t x = 0 ∧ (∀ i, dx (w t) i x = 0) ∧ backward w t x = 0 := by
  have h0 (s : ℝ) : x ∉ tsupport (w s) :=
    fun h => hx (box_subset_envelope a (closure_mono (hc s) h))
  have hw (s : ℝ) : w s x = 0 := by
    by_contra h
    exact h0 s (subset_closure (show x ∈ Function.support (w s) from h))
  have hdx (i : Fin 3) : x ∉ tsupport (dx (w t) i) :=
    fun h => h0 t (tsupport_fderiv_apply_subset ℝ (direction i) h)
  refine ⟨hw t,fun i => ?_,?_⟩
  · rw [dx,fderiv_of_notMem_tsupport ℝ (h0 t)]
    rfl
  have hl : lap (w t) x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dx,fderiv_of_notMem_tsupport ℝ (hdx i)]
    rfl
  simp [backward,hw,hl]

/-- One-sided weighted estimate before the geometric bounds on the three
cutoff faces. The only cited input is Tao's general inequality. -/
theorem weighted_bound (tao : Tao41) {S P a b : ℝ} {w : Velocity} {cost : Pressure}
    (hS : 0 < S) (hS' : S ≤ 1) (ha : 100*(1+P^2) ≤ a) (hb : 3*b^2 ≤ 2*q)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hc : HasCompactSupport (Function.uncurry w))
    (hs : ∀ t, Function.support (w t) ⊆ box a)
    (hcost : FiniteIntegral S cost) (hpos : ∀ t ∈ Icc 0 S, ∀ x, 0 ≤ cost t x)
    (hL : ∀ t ∈ Icc 0 S, ∀ x ∈ envelope a,
      ‖backward w t x‖^2 ≤ 3*b^2*gradSq (w t) x + 3*P^2*‖w t x‖^2 +
        cost t x / Real.exp (g S a t x)) :
    total S (bulk S a w) ≤ flux w (g S a) S - flux w (g S a) 0 + total S cost := by
  obtain ⟨hp,hr,hq⟩ := finite_pairs S hw (smooth_g S a) hc
  have hcomm := combine tao hw (smooth_g S a) hc hS hp hr hq
  rw [← sub_le_iff_le_add,← total_sub (finite_bulk S a hw hc) hcost]
  refine le_trans (total_mono ((finite_bulk S a hw hc).sub hcost) ?_ ?_) hcomm
  · have he : (fun t x => (commutator w (g S a) t x +
          4*q*squareDensity w (g S a) t x) * Real.exp (g S a t x)) =
        (fun t x => principal w (g S a) t x - 1/2 * residual w (g S a) t x +
          4*q*squareTerm w (g S a) t x) := by
      funext t x
      unfold commutator principal residual squareTerm
      ring
    rw [he]
    exact (hp.sub (hr.const_mul (1/2))).add (hq.const_mul (4*q))
  intro t ht x
  by_cases hx : x ∈ envelope a
  · have h := mul_le_mul_of_nonneg_right (absorb ha hS' ht hx w hb (hL t ht x hx))
      (Real.exp_pos (g S a t x)).le
    rw [sub_mul,div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h
    exact h
  obtain ⟨hw₀,hw₁,hw₂⟩ := outside hs hx t
  simp [bulk,commutator,squareDensity,gradSq,hessianPair,hw₀,hw₁,hw₂,hpos t ht x]

end Slab
end CriticalFlow
