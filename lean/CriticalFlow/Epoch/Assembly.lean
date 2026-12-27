-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Epoch.Marks
public import CriticalFlow.Appendix.Theorem

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Regular

open Real

theorem EpochInputs.sob (h : EpochInputs) : Sobolev3D := by
  obtain ⟨C,hc,H⟩ := h.sobolev
  refine ⟨C,hc,?_⟩
  intro f h₁ h₂ h₃
  have hm := (memLp_two_iff_integrable_sq_norm h₁.continuous.aestronglyMeasurable).mpr h₂
  obtain ⟨h₆,hb⟩ := H f h₁ hm h₃
  exact ⟨h₆,by rw [← toReal_eLpNorm]; exact hb⟩

def Clear (D : Finset Site) (x : Space) :=
  ∀ j ∈ D, ∀ y ∈ unitCube j, 10 ≤ dist x y

/-- The remaining good-point argument of Section 2. The threshold
8/N may be decreased by any prescribed fixed factor. -/
def GoodCubes : Prop :=
  ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
  ∀ a₀ : ℝ, 0 < a₀ → a₀ ≤ 1 → 2*a₀ ≤ b/2 →
  ∀ Z : ℝ, 1 ≤ Z → ∃ N F : ℝ → ℝ, PolynomialBound N ∧ PolynomialBound F ∧
    ∀ M : ℝ, 2 ≤ M → Z*M^2 ≤ N M ∧
    ∀ {u v p J}, Decomposition u v p J a₀ M →
      ∃ s : ℝ, -(3/4) ≤ s ∧ s ≤ -(9/16) ∧
      ∀ D : Finset Site, Marked u s b (N M) D →
        ∀ t ∈ J, s ≤ t → ∀ x : Space, Clear D x →
          ‖u t x‖ ≤ 2*b ∧ √(gradSq (u t) x) + jet u 2 t x ≤ F M

lemma enlarge {F : ℝ → ℝ} (h : PolynomialBound F) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 2 ≤ M → F (b*M) ≤ C*M^C ∨ b*M < 2 := by
  obtain ⟨d,hd,H⟩ := h
  let B := max b 1
  have hb : b ≤ B := le_max_left _ _
  have hb' : 1 ≤ B := le_max_right _ _
  have hp : 0 < B := by linarith
  let C := d + B^d
  have hc : d ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,by linarith,?_⟩
  intro M hm
  have hm' : 0 < M := by linarith
  rcases lt_or_ge (b*M) 2 with h'|h'
  · exact Or.inr h'
  left
  calc
    _ ≤ _ := (H (b*M) h').2
    _ ≤ (B*M)^d := rpow_le_rpow (by linarith) (by gcongr) (by linarith)
    _ = B^d*M^d := mul_rpow hp.le hm'.le
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by linarith : 0 ≤ d))
      (rpow_le_rpow_of_exponent_le (by linarith) hc) (by positivity) (by linarith)

theorem marked_epoch {c C D : ℝ} (hc : 0 < c) (hC : 0 < C) (T : SmoothTimes c C)
    (pot : PotentialFacts D)
    {u v p J a₀ M} (dec : Decomposition u v p J a₀ M) (hm : 2 ≤ M)
    {s b N P μ : ℝ} (ha : 0 ≤ a₀) (ha' : a₀ ≤ 1) (hab : 2*a₀ ≤ b/2)
    (hda : D^2*a₀ ≤ b/4) (hs : -(3/4) ≤ s) (hs' : s ≤ -(9/16))
    (hmn : M ≤ N) (hnc : c⁻¹ ≤ N) (hnC : C ≤ N)
    (hnb : 4*D^2 ≤ b*N) (hnd : 2*(D*(D+D^3)) ≤ N)
    (hp : sourceCost N ≤ P) (hb : 2*b ≤ μ)
    (hbudget : CubeBudget u s b N)
    (good : ∀ D : Finset Site, Marked u s b N D →
        ∀ t ∈ J, s ≤ t → ∀ x : Space, Clear D x →
          ‖u t x‖ ≤ 2*b ∧ √(gradSq (u t) x) + jet u 2 t x ≤ P) :
    ∃ D, epoch u J μ P s D := by
  have hn := hm.trans hmn
  obtain ⟨A,hA,hcard⟩ := mark (by linarith) (by linarith) hn hbudget
  have hn' : 0 < N := by linarith
  have h₃ : N^3 ≤ P := by
    unfold sourceCost at hp
    linarith [power_grows hn (by decide : 3 ≤ 151),show 0 < N^151 by positivity]
  have hp' : 4 ≤ P := by
    nlinarith [power_grows hn (by decide : 2 ≤ 3)]
  have h₄ : 1/(4*P) ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨A,hp',hs,by linarith,hcard.trans h₃,?_,?_⟩
  · intro t ht hst x hx
    obtain ⟨h₁,h₂⟩ := good A hA t ht hst x hx
    exact ⟨h₁.trans hb,h₂⟩
  intro k hk
  exact marked_source hc hC T pot dec (by linarith) ha ha' hab hda hs (by linarith)
    hn hmn hnc hnC hnb hnd hp k (hbudget.integrable k) (hbudget.power k) ((hA k).mp hk)
    (by simpa using hbudget.total {k})

theorem epoch_of_good (h : EpochInputs) (good : GoodCubes) : EpochTheorem := by
  obtain ⟨D,pot⟩ := h.potential
  have hd : 0 < D := zero_lt_one.trans_le pot.one
  obtain ⟨c,C,hc,hC,T⟩ := smooth_times h.sob h.heat h.oseen h.duhamel
    (Interior.interior_estimate h.interior)
  obtain ⟨L,hl,H⟩ := tenth_budget h.sobolev
  obtain ⟨E,he,hold⟩ := h.holder
  obtain ⟨b₀,hb₀,G⟩ := good
  refine ⟨b₀,hb₀,?_⟩
  intro μ hμ hμ'
  let b := μ/2
  have hb : 0 < b := by unfold b; positivity
  let a₀ := min 1 (min (b/4) (b/4/D^2))
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  have ha₁ : a₀ ≤ 1 := min_le_left _ _
  have ha₂ : a₀ ≤ b/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : D^2*a₀ ≤ b/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨a,B,ha,ha',hB,S⟩ := establish_split h.mild h.testing h.sobolev ha₀
  let Z := 1 + c⁻¹ + C + 4*D^2/b + 2*(D*(D+D^3)) + E*L
  have he' := zero_le_one.trans he
  have hz : 1 ≤ Z := by
    unfold Z
    linarith [inv_pos.mpr hc, show 0 < 4*D^2/b by positivity,
      show 0 < 2*(D*(D+D^3)) by positivity, mul_nonneg he' hl.le]
  obtain ⟨N,F,hN,hF,Hgood⟩ := G b hb (by unfold b; linarith) a₀ ha₀ ha₁ (by linarith) Z hz
  have hP : PolynomialBound (fun x => sourceCost (N x) + F x) :=
    ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 4)).mul (hN.pow 151)).add hF
  obtain ⟨Q,hq,HQ⟩ := enlarge hP B
  refine ⟨a,a₀,Q,ha,ha',hq,?_⟩
  intro M hm u p J hu hinit
  obtain ⟨v,dec⟩ := S M hm u p J hu hinit
  let M' := B*M
  have hm' : 2 ≤ M' := hm.trans (le_mul_of_one_le_left (by linarith) hB)
  have hQ := (HQ M hm).resolve_right (not_lt.mpr hm')
  obtain ⟨hN',hgood⟩ := Hgood M' hm'
  obtain ⟨s,hs,hs',gh⟩ := hgood dec
  have hm₂ : 1 ≤ M'^2 := by nlinarith
  have hz' : Z ≤ N M' := (le_mul_of_one_le_right (by linarith) hm₂).trans hN'
  have hmN : M' ≤ N M' := (show M' ≤ M'^2 by nlinarith).trans
    ((le_mul_of_one_le_left (sq_nonneg _) hz).trans hN')
  have hsum : c⁻¹+C+4*D^2/b+2*(D*(D+D^3))+E*L ≤ N M' := by unfold Z at hz'; linarith
  have hpos := inv_pos.mpr hc
  have h₁ : 0 < 4*D^2/b := by positivity
  have h₂ : 0 < 2*(D*(D+D^3)) := by positivity
  have h₃ := mul_nonneg he' hl.le
  have h₄ : 4*D^2 ≤ b*N M' := by
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp (by linarith)
  have h₅ : E*L ≤ Z := by unfold Z; linarith
  obtain ⟨hi,hbudget⟩ := H dec hm'
  have hbud : CubeBudget u s b (N M') := by
    refine excess_budget dec he hold (by linarith) (by linarith) (by linarith) hi ?_
    exact (mul_le_mul_of_nonneg_left hbudget he').trans
      (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)).trans hN')
  obtain ⟨_,_,hf⟩ := hF
  have hp' := (hf M' hm').1
  have hnn : 0 ≤ sourceCost (N M') := by
    have : 0 ≤ N M' := by linarith
    unfold sourceCost
    positivity
  change sourceCost (N M') + F M' ≤ Q*M^Q at hQ
  refine ⟨s,marked_epoch hc hC T pot dec hm' ha₀.le ha₁ (by linarith) ha₃ hs hs' hmN
    (by linarith) (by linarith) h₄ (by linarith) (by linarith)
    (by unfold b; linarith) hbud ?_⟩
  intro A hA t ht hst x hx
  have h' := gh A hA t ht hst x hx
  exact ⟨h'.1,h'.2.trans (by linarith)⟩

end Regular
end CriticalFlow
