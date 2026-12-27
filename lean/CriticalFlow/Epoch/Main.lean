-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Epoch.GoodPoint
public import CriticalFlow.Global
public import CriticalFlow.Joint

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Regular

open Real

/-- Coefficients for the large parameter are chosen before the velocity
and energy budget. In particular the Hölder exponent and both Stokes
constants are independent of the solution. -/
lemma parameter {ε C α D W b Z B c E L : ℝ} (he : 0 < ε) (hb : 0 < b)
    (hc : 0 < c) (ha : 0 < α) (ha' : α ≤ 1) (hd : 1 ≤ D)
    (hw : 0 < W) (hW : Counting.RowBound W) (hjs : Regularity ε C α)
    (cz : RieszLocalization D) (hz : 1 ≤ Z) :
    ∃ X : ℝ → ℝ, PolynomialBound X ∧ PolynomialBound (fun M => markScale (X M) α) ∧
      ∀ M : ℝ, 2 ≤ M → Z*M^2 ≤ X M ∧ B*M ≤ X M ∧
        testRadius (X M)^2 ≤ c*M^(-2:ℝ)/4 ∧ E*L*M^2 ≤ X M ∧
          GoodPointData ε C α D W b (X M) := by
  have hlarge : ∀ᶠ T in atTop, 4 ≤ T ∧ D ≤ T ∧ b ≤ T ∧ 4*C/b ≤ T ∧
      massCost D W/ε ≤ T ∧ 625*W*8/((b/2)^3*ballVolume) < T ∧
      Z ≤ T ∧ B ≤ T ∧ 4/c ≤ T ∧ E*L ≤ T := by
    exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_gt_atTop _).and
        ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
          ((eventually_ge_atTop _).and (eventually_ge_atTop _)))))))))
  obtain ⟨T,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hlarge.exists
  let X := fun M : ℝ => T*M^2
  have ht : 0 < T := by linarith
  have hx : PolynomialBound X :=
    (PolynomialBound.constant ht.le).mul (PolynomialBound.id_bound.pow 2)
  refine ⟨X,hx,hx.mul (((hx.pow 16).mul ((hx.pow 17).rpow
    (by positivity : (0:ℝ) ≤ 1/α))).pow 5),?_⟩
  intro M hm
  have hm' : 0 < M := by linarith
  have htx : T ≤ X M := le_mul_of_one_le_right ht.le (by nlinarith)
  have hmin := h₀.trans htx
  have hv := ballVolume_pos
  refine ⟨mul_le_mul_of_nonneg_right h₆ (sq_nonneg _),?_,?_,
    mul_le_mul_of_nonneg_right h₉ (sq_nonneg _),
    hjs,cz,hW,hw,ha,ha',hd,h₁.trans htx,hmin,hb,h₂.trans htx,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right h₇ hm'.le).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) ht.le)
  · refine (radius_bounds hmin).2.2.2.2.trans ?_
    rw [rpow_neg hm'.le, show M^(2:ℝ) = M^2 by norm_num]
    have ht₈ := (div_le_iff₀ hc).mp h₈
    unfold X
    field_simp
    linarith
  · rw [mul_comm b]; exact (div_le_iff₀ hb).mp (h₃.trans htx)
  · rw [mul_comm ε]; exact (div_le_iff₀ he).mp (h₄.trans htx)
  · rw [mul_comm _ (X M)]
    exact (div_lt_iff₀ (by positivity)).mp (h₅.trans_le htx)

theorem good_cubes (G : GlobalInputs) : GoodCubes := by
  have H := G.toEpochInputs
  have int := Interior.interior_estimate H.interior
  obtain ⟨ε,C,α,he,hc,ha,ha',hjs⟩ := regularity G.js G.scaled G.affine
  obtain ⟨D,hd,cz⟩ := G.riesz
  obtain ⟨W,hw,hW⟩ := kernel_bound
  obtain ⟨c,B,hc',_,hB,margin⟩ := initial_regular_margin_for_vw H.sob H.heat H.oseen H.duhamel int
  obtain ⟨F,hF,f⟩ := derivative_cost int hc
  obtain ⟨L,hl,H₁⟩ := tenth_budget H.sobolev
  obtain ⟨E,hE,hold⟩ := H.holder
  refine ⟨1,one_pos,?_⟩
  intro b hb _ a₀ h₀ h₁ h₂ Z hz
  obtain ⟨X,hX,hN,hpar⟩ := parameter (B := B) (E := E) (L := L) he hb hc' ha ha' hd hw hW hjs cz hz
  refine ⟨fun M => markScale (X M) α,fun M => F (X M),hN,hF X hX,?_⟩
  intro M hm
  obtain ⟨hz',hB',hτ,hex,data⟩ := hpar M hm
  have hxn := (zoom_bounds data.x_min ha ha').2.2.2.2
  refine ⟨hz'.trans hxn,?_⟩
  intro u v p J dec
  have hm' : 0 < M := by linarith
  have hsub : Icc (-(3/4:ℝ)) (-(1/2:ℝ)) ⊆ J :=
    fun _ ht => dec.on_open ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨s,_,hs,hend,_,_,hearly⟩ := margin u v p J a₀ M hm h₀.le h₁ hsub
    dec.flow dec.mild dec.grad dec.bound
  have hτpos : 0 < c*M^(-2:ℝ)/4 := by positivity
  have hs' : s ≤ -(9/16:ℝ) := by linarith
  have hs₁ (σ : ℝ) (hσ : σ ∈ Icc (s-testRadius (X M)^2) (s+testRadius (X M)^2))
      (y : Space) : ‖u σ y‖ ≤ X M := by
    have hσ' : σ ∈ Icc (s-c*M^(-2:ℝ)/4) (s+c*M^(-2:ℝ)/4) :=
      ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
    exact (hearly _ hσ' y).1.trans hB'
  obtain ⟨hi,hu⟩ := H₁ dec hm
  have hbgt : CubeBudget u s b (markScale (X M) α) := by
    refine excess_budget dec hE hold (by linarith) (by linarith) (by linarith) hi ?_
    exact (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hE)).trans
      (by rw [← mul_assoc]; exact hex.trans hxn)
  have hmX : M ≤ X M := (show M ≤ M^2 by nlinarith).trans
    ((le_mul_of_one_le_left (sq_nonneg M) hz).trans hz')
  refine ⟨s,hs,hs',?_⟩
  intro A marks t ht hst x clear
  obtain ⟨hlow,hr⟩ := good_point data dec h₁ hm hmX hs hs' hbgt hs₁ marks clear t ht hst
  refine ⟨hlow,f dec.flow.toSolution data.x_min (subset_univ _) ?_ hr⟩
  intro σ hσ
  have hrad := radius_bounds data.x_min
  have hσ' : -1 < σ := by nlinarith [hσ.1,hrad.1,hrad.2.2.2.1]
  rcases eq_or_lt_of_le hσ.2 with e|e
  · rwa [e]
  exact dec.on_open ⟨hσ',e.trans_le (dec.time_le ht)⟩

/-- Proposition 2.1. -/
theorem global_epoch (G : GlobalInputs) : EpochTheorem :=
  epoch_of_good G.toEpochInputs (good_cubes G)

/-- Theorem 5.1 for all spatial derivatives. -/
theorem global_bound (G : GlobalInputs) : GlobalBound :=
  global_of_epoch (global_epoch G) (Interior.interior_estimate G.interior) G.tao G.gaussian
    G.extension G.cutoffs G.vorticity_law G.scaled

end Regular
end CriticalFlow
