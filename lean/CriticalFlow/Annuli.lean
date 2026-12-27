-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Mass

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

def scale (R K : ℝ) (i : ℕ) := R / (2*K)^i

theorem measurable_annulus (x : Space) (r R : ℝ) : MeasurableSet (annulus x r R) :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet.inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet

private theorem outer_le {R K : ℝ} (hR : 0 < R) (hK : 2 ≤ K) {i j : ℕ} (hij : i < j) :
    K * scale R K j ≤ scale R K i := by
  have hk : 0 < K := by linarith
  calc
    _ ≤ K * scale R K (i+1) := by
      apply mul_le_mul_of_nonneg_left _ hk.le
      exact div_le_div_of_nonneg_left hR.le (by positivity)
        (pow_le_pow_right₀ (by linarith : 1 ≤ 2*K) hij)
    _ = scale R K i / 2 := by unfold scale; rw [pow_succ]; field_simp
    _ ≤ scale R K i := half_le_self (by unfold scale; positivity)

def ringAt (x : Space) (R K : ℝ) (i : ℕ) : Set Space :=
  annulus x (scale R K i) (K * scale R K i)

theorem geometric_disjoint (x : Space) {R K : ℝ} (hR : 0 < R) (hK : 2 ≤ K) :
    Pairwise (Function.onFun Disjoint (ringAt x R K)) := by
  have h : ∀ i j, i < j → Disjoint (ringAt x R K i) (ringAt x R K j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      (not_lt_of_ge (outer_le hR hK hij)) (hi.1.trans hj.2)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact h i j hlt
  · exact (h j i hlt).symm

/-- For any disjoint measurable sets of cubic mass at least e, the total
cubic mass on the ambient region bounds their number. -/
theorem disjoint_mass {ι : Type} (v : Space → Space) (Ω : Set Space)
    (hi : IntegrableOn (fun y => ‖v y‖^3) Ω volume)
    (F : Finset ι) (B : ι → Set Space) (hm : ∀ i ∈ F, MeasurableSet (B i))
    (hsub : ∀ i ∈ F, B i ⊆ Ω) (hdis : (F : Set ι).PairwiseDisjoint B)
    (e : ℝ) (hcost : ∀ i ∈ F, e ≤ cubeMass v (B i)) :
    (F.card : ℝ) * e ≤ cubeMass v Ω := by
  have hU : (⋃ i ∈ F, B i) ⊆ Ω := iUnion₂_subset hsub
  calc
    _ = ∑ _i ∈ F, e := by simp
    _ ≤ ∑ i ∈ F, cubeMass v (B i) := Finset.sum_le_sum hcost
    _ = cubeMass v (⋃ i ∈ F, B i) := by
      exact (integral_biUnion_finset F hm hdis (fun i h => hi.mono_set (hsub i h))).symm
    _ ≤ cubeMass v Ω :=
      setIntegral_mono_set hi (Eventually.of_forall fun y => by simp)
        (Eventually.of_forall fun _ => @hU _)

/-- If every scale with rU > μ carries the annular energy lower bound,
there can be only finitely many such consecutive geometric scales. -/
theorem speed_from_annuli :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (v : Space → Space) (Ω : Set Space) (x : Space) (R K μ A : ℝ),
      0 < R → 2 ≤ K → 0 < μ → IntegrableOn (fun y => ‖v y‖^3) Ω volume →
      cubeMass v Ω ≤ A^3 →
      (∀ r : ℝ, 0 < r → r ≤ R → r * ‖v x‖ > μ →
        annulus x r (K*r) ⊆ Ω ∧ r * exp (-K) ≤ energy v (annulus x r (K*r))) →
      ∀ n : ℕ, A^3 * exp (D*K) < n → R * ‖v x‖ ≤ μ * (2*K)^n := by
  obtain ⟨D,hD,hc⟩ := cubic_of_energy
  refine ⟨D,hD,?_⟩
  intro v Ω x R K μ A hR hK hμ hi hA he n hn
  have hk : 0 < K := by linarith
  have hk' : 1 ≤ 2*K := by linarith
  by_contra! hbad
  have charge (i : ℕ) (h : i ∈ Finset.range n) : ringAt x R K i ⊆ Ω ∧
      exp (-(D*K)) ≤ cubeMass v (ringAt x R K i) := by
    have hr : 0 < scale R K i := by unfold scale; positivity
    have hr' : scale R K i ≤ R := div_le_self hR.le (one_le_pow₀ hk')
    have hl : μ < scale R K i * ‖v x‖ := by
      unfold scale
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hk' (Finset.mem_range.mp h).le) hμ.le) hbad
    obtain ⟨hs,hlow⟩ := he _ hr hr' hl
    exact ⟨hs,hc v x _ K _ hr hK (fun _ hy => hy.2) (hi.mono_set hs) hlow⟩
  have hsum := (disjoint_mass v Ω hi (Finset.range n) (ringAt x R K)
    (fun i _ => measurable_annulus _ _ _) (fun i h => (charge i h).1)
    (fun _ _ _ _ h => geometric_disjoint x hR hK h) _ (fun i h => (charge i h).2)).trans hA
  rw [Finset.card_range, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hsum
  exact hn.not_ge hsum

end CriticalFlow
