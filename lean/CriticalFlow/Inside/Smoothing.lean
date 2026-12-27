-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Testing
public import CriticalFlow.Inside.ShortTime

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

theorem smoothing (c : Constants) (js : JiaSverak21)
    (cz : ∃ D, 0 < D ∧ LocalRiesz c.T D)
    (gn : ∃ D, 0 < D ∧ BallInterpolation D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, Checked c C X ∧ Smoothing c C X := by
  obtain ⟨C,hC,H⟩ := tested c js cz
  obtain ⟨B,_,G⟩ := gn
  obtain ⟨M,hM⟩ := c.riesz.cz_bound
  obtain ⟨D,hD,T⟩ := Short.exists_short_time_local_energy M c.B c.E c.D
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop B,eventually_ge_atTop D,eventually_ge_atTop (64:ℝ)]
    with X check hB hd hx
  refine ⟨check,?_⟩
  intro U P A R f ha hr s hs hg r hpos hsmall htop y hy
  let l := X^10*r
  have scale : Scales X r l := ⟨hx,hpos,hsmall,rfl⟩
  have hwindow : GoodWindow R y (s+r^2) r l := by
    refine ⟨hpos,scale.order,scale.le_one,?_,fits f.data.hR100 hy scale.le_one⟩
    rw [add_sub_cancel_right]
    exact Icc_subset_Icc (by linarith [hs.1]) htop
  obtain ⟨h₁,h₂⟩ := T f.data hM hs scale.hp.le hg (sq_pos_of_pos hpos)
    htop hy scale.lp (by linarith [scale.le_one])
  have hb := scale.short_cost hD.le hd (by linarith [f.data.hA] : 0 ≤ A) ha scale.hp.le le_rfl
  have hsub : Icc s (s+r^2) ⊆ Icc (-1:ℝ) 0 := Icc_subset_Icc (by linarith [hs.1]) htop
  have hspace : closedBall y l ⊆ ball (0:Space) (2*R) :=
    (fits f.data.hR100 hy scale.le_one).trans (ball_subset_ball (by linarith [f.data.hR100]))
  have hV := G f.V y s r l (r/X^4) hpos (by linarith [scale.order]) (by positivity)
    (f.data.V_smooth.mono (prod_mono hsub hspace)) (fun t ht => (h₁ t ht).trans hb)
    (h₂.trans hb)
  exact check f ha hr y (s+r^2) r l scale hwindow
    (Or.inr (hV.trans (interpolation_cost hpos scale.one hB)))

def SizeBound (U : Velocity) (t : ℝ) (y : Space) :=
  ‖U t y‖ + √(gradSq (U t) y) + jet U 2 t y

/-- Uniform spatial derivative bounds after any affordable regular
time, including the top face. The cutoff enstrophy at the initial
slice need only be bounded by X². -/
def AfterSlice (c : Constants) (D X : ℝ) : Prop :=
  ∀ {U P A R}, ∀ f : Flow c U P A R, A ≤ X → 2*c.B*A ≤ R →
    ∀ s ∈ Icc (-7/8:ℝ) 0, dirichlet f s ≤ X^2 →
    ∀ r : ℝ, 0 < r → r ≤ (X^40)⁻¹ → s+r^2 ≤ 0 →
      ∀ y ∈ ball (0:Space) (R/2), SizeBound U (s+r^2) y ≤ D/r^3

theorem after_slice (c : Constants) (js : JiaSverak21)
    (cz : ∃ D, 0 < D ∧ LocalRiesz c.T D) (gn : ∃ D, 0 < D ∧ BallInterpolation D)
    (int : InteriorEstimate) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ᶠ X in atTop, Checked c C X ∧ AfterSlice c D X := by
  obtain ⟨C,hc,H⟩ := smoothing c js cz gn
  obtain ⟨D,hd,F⟩ := derivative_at int hc
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [H,eventually_ge_atTop (64:ℝ)] with X hx hx'
  refine ⟨hx.1,?_⟩
  intro U P A R f ha hr s hs hg r hpos hsmall htop y hy
  have h1 := hsmall.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ X)))
  refine F f.data.sol hpos h1 ?_ ?_ (hx.2 f ha hr s hs hg r hpos hsmall htop y hy)
  · intro t ht
    exact ⟨by nlinarith [ht.1,hs.1],ht.2.trans htop⟩
  · exact (ball_subset_closedBall.trans
      (fits f.data.hR100 hy (by linarith : r/2 ≤ 1))).trans
        (ball_subset_ball (by linarith [f.data.hR100]))

theorem after_interval {c : Constants} {D X : ℝ} (h : AfterSlice c D X)
    (hd : 0 < D) (hx : 2 ≤ X)
    {U P A R} (f : Flow c U P A R) (ha : A ≤ X) (hr : 2*c.B*A ≤ R)
    {s : ℝ} (hs : s ∈ Icc (-7/8:ℝ) 0) (hg : dirichlet f s ≤ X^2)
    {d : ℝ} (hd' : 0 < d) (hlen : d ≤ (X^80)⁻¹) (htop : s+d ≤ 0) :
    ∀ t ∈ Icc (s+d/2) (s+d), ∀ y ∈ ball (0:Space) (R/2),
      SizeBound U t y ≤ 8*D*(d⁻¹)^3 := by
  intro t ht y hy
  have hr' : 0 < t-s := by linarith [ht.1]
  have he : √(t-s) ≤ (X^40)⁻¹ := by
    have hx' : 0 < X := by linarith
    rw [sqrt_le_iff,inv_pow,← pow_mul]
    exact ⟨by positivity, (show t-s ≤ d by linarith [ht.2]).trans hlen⟩
  have he' : s + √(t-s)^2 = t := by rw [sq_sqrt hr'.le,add_sub_cancel]
  have ht' := h f ha hr s hs hg _ (sqrt_pos.mpr hr') he
    (by rw [he']; exact ht.2.trans htop) y hy
  rw [he'] at ht'
  have hle : d ≤ 1 := hlen.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hd₂ : d/2 ≤ √(t-s) :=
    le_sqrt_of_sq_le (by nlinarith [ht.1])
  calc
    _ ≤ _ := ht'
    _ ≤ D/(d/2)^3 := div_le_div_of_nonneg_left hd.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hd₂ 3)
    _ = _ := by field_simp; norm_num

end Inside
end CriticalFlow
