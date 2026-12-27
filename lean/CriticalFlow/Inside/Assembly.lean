-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.RegularRegion
public import CriticalFlow.Inside.Source

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

def buffer (c : Constants) (A N Q : ℝ) := 100 + A + 4*Q + 2*c.B*A*N^3

lemma buffer_bounds {c : Constants} {A N Q R : ℝ} (ha : 2 ≤ A)
    (hn : 2 ≤ N) (hq : 4 ≤ Q) (hr : buffer c A N Q ≤ R) :
    100 ≤ buffer c A N Q ∧ A ≤ R ∧ 4*Q ≤ R ∧ 2*c.B*A ≤ R ∧
    2*c.B*(A/R) ≤ (N^3)⁻¹ := by
  have hb := c.bpos
  have ha' : 0 < A := by linarith
  have hp : 0 < N := by linarith
  have h₁ : 2*c.B*A ≤ 2*c.B*A*N^3 := le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by linarith))
  have h₂ : 0 < 2*c.B*A := by positivity
  unfold buffer at *
  have hR : 0 < R := by linarith
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [← mul_div_assoc,← one_div,div_le_div_iff₀ hR (by positivity)]
  linarith

theorem assemble {c : Constants} {X Y N Q A μ R D : ℝ}
    (hd : 0 < D) (hd' : D ≤ X) (hx : 64 ≤ X) (hy : Y = X^300)
    (hn : Y^2000 ≤ N) (hq : N^4000 ≤ Q)
    (after : AfterSlice c D X) (clear : ClearRegion c μ X Y N) (src : Sources c X N Q)
    (ha : 2 ≤ A) (ha' : A ≤ X) (he : 16*c.L*(1+A)^4 ≤ X) :
    4 ≤ Q ∧ 100 ≤ buffer c A N Q ∧
    (buffer c A N Q ≤ R → ∀ (U : Velocity) (p : Pressure) (Ω : Set Space) (I : Set ℝ),
      IsOpen Ω → IsOpen I → closedBall 0 (2*R) ⊆ Ω → Icc (-1:ℝ) 0 ⊆ I →
      Solution U p Ω I → critical U (ball 0 (2*R)) (Icc (-1) 0) A →
        ∃ s F, EpochAt U (R/4) μ Q s F) := by
  have h₂ : 2 ≤ X := by linarith
  have hY : X ≤ Y := by rw [hy]; exact grow h₂ (by decide)
  have hN : Y ≤ N := (grow (h₂.trans hY) (by decide)).trans hn
  have hn₂ := h₂.trans (hY.trans hN)
  have hQ : N ≤ Q := (grow hn₂ (by decide)).trans hq
  have hq' : 4 ≤ Q := by linarith
  have hq₀ : 0 < Q := by linarith
  have hb := (buffer_bounds ha hn₂ hq' (le_refl (buffer c A N Q))).1
  refine ⟨hq',hb,?_⟩
  intro hr U p Ω I ho hi hspace htime sol crit
  obtain ⟨_,haR,hrQ,hr₁,hr₂⟩ := buffer_bounds ha hn₂ hq' hr
  obtain ⟨q,b,V,e,w,χ,hf⟩ := c.setup ho hi ha (hb.trans hr) haR hspace htime sol crit
  let f : Flow c U p A R := ⟨q,b,V,e,w,χ,hf⟩
  obtain ⟨t,s,h⟩ := first_interval after hd hx hd' ha' he f hr₁
  have hs : -1 ≤ s := by linarith [h.start]
  have hs' : s ≤ 0 := by linarith [h.stop]
  have hnA : A^4 ≤ N := (pow_le_pow_left₀ (by linarith) (ha'.trans hY) 4).trans
    ((power_grows (h₂.trans hY) (by decide)).trans hn)
  obtain ⟨F,hmark,hcard⟩ := mark hs hs' hn₂ (clipped_budget f hs hs' hnA)
  have hY₀ : 0 < Y := by linarith
  have hsmall := hr₂.trans (inv_anti₀ (by positivity : 0 < Y^3)
    (pow_le_pow_left₀ hY₀.le hN 3))
  refine ⟨s,F,hq',h.start,?_,hcard.trans ((power_grows hn₂ (by decide)).trans hq),?_,?_⟩
  · have hl : 1/(4*Q) ≤ 1/16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [h.stop]
  · intro σ hσ x hx' hcl
    obtain ⟨h₁,h₂'⟩ := clear f ha' hr₁ hsmall h hmark σ hσ x hx' hcl
    exact ⟨h₁,h₂'.trans hQ⟩
  · exact fun k hk hk' => src f ha' he hr₁ hr₂ hrQ h k hk' ((hmark k).mp hk)

theorem construct {c : Constants} {μ C D M F B : ℝ}
    (hμ : 0 < μ) (hc : 0 < C) (hd : 0 < D) (hm : 0 < M)
    (int : InteriorEstimate) (m : MollifierBounds F) (var : Variation c M) (T : PotentialFacts B)
    (reg : ∀ᶠ X in atTop, Checked c C X ∧ AfterSlice c D X) :
    ∃ P L : ℝ → ℝ, PolynomialBound P ∧ PolynomialBound L ∧
      ∀ A : ℝ, 2 ≤ A → 4 ≤ P A ∧ 100 ≤ L A ∧
      ∀ R : ℝ, L A ≤ R → ∀ (U : Velocity) (p : Pressure) (Ω : Set Space) (I : Set ℝ),
      IsOpen Ω → IsOpen I → closedBall 0 (2*R) ⊆ Ω → Icc (-1:ℝ) 0 ⊆ I →
      Solution U p Ω I → critical U (ball 0 (2*R)) (Icc (-1) 0) A →
        ∃ s F, EpochAt U (R/4) μ (P A) s F := by
  have hafter : ∀ᶠ X in atTop, AfterSlice c D X := reg.mono (fun _ h => h.2)
  have hclear := clear_region hμ int hc (reg.mono (fun _ h => h.1)) hm var
  have hsrc := sources m hm var T hd hafter
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 (hafter.and (hclear.and hsrc))
  obtain ⟨K,hK,hK',hK'',hK₀⟩ := ((eventually_ge_atTop Z).and ((eventually_ge_atTop D).and
    ((eventually_ge_atTop (16*c.L)).and (eventually_ge_atTop (64:ℝ))))).exists
  let X := fun A : ℝ => K*(1+A)^4
  let Y := fun A => (X A)^300
  let N := fun A => (Y A)^2000
  let Q := fun A => (N A)^4000
  have hk : 0 < K := by linarith
  have hx : PolynomialBound X := (PolynomialBound.constant hk.le).mul
    (((PolynomialBound.constant zero_le_one).add PolynomialBound.id_bound).pow 4)
  have hn : PolynomialBound N := (hx.pow 300).pow 2000
  have hq : PolynomialBound Q := hn.pow 4000
  have hb := c.bpos
  refine ⟨Q,fun A => buffer c A (N A) (Q A),hq,?_,?_⟩
  · exact (((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 100)).add PolynomialBound.id_bound).add
      ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 4)).mul hq)).add
        (((PolynomialBound.constant (by positivity : 0 ≤ 2*c.B)).mul PolynomialBound.id_bound).mul
          (hn.pow 3))
  intro A ha
  have ha' : 2 ≤ 1+A := by linarith
  have h₁ : K ≤ X A := le_mul_of_one_le_right hk.le (one_le_pow₀ (by linarith))
  have h₂ : A ≤ X A := (show A ≤ 1+A by linarith).trans
    ((grow ha' (by decide : 1 ≤ 4)).trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have h₃ : 16*c.L*(1+A)^4 ≤ X A := mul_le_mul_of_nonneg_right hK'' (by positivity)
  obtain ⟨hafter',hclear',hsrc'⟩ := hZ _ (hK.trans h₁)
  have hy : X A ^ 6 ≤ Y A := power_grows (by linarith) (by decide)
  have hY : 2 ≤ Y A := (by linarith : 2 ≤ X A).trans (grow (by linarith) (by decide))
  have hn' : X A ^ 6 ≤ N A := hy.trans (grow hY (by decide))
  have H := fun (R : ℝ) => assemble (R := R) hd (hK'.trans h₁) (hK₀.trans h₁)
    (Y := Y A) (N := N A) (Q := Q A) rfl le_rfl le_rfl hafter'
    (hclear' _ _ rfl le_rfl) (hsrc' _ _ hn' le_rfl) ha h₂ h₃
  exact ⟨(H 0).1,(H 0).2.1,fun R => (H R).2.2⟩

end Inside
end CriticalFlow
