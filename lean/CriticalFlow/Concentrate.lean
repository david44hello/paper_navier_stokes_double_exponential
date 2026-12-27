-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.BoxRegion

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Propagation

def radius (P a : ℝ) := 200000*P*a^2

def loss (C Q P a : ℝ) :=
  C*a^2 + unitVolume*(radius P a)^3*(16*Q*(10*P))^2

def budget (C Q P a : ℝ) := radius P a + 3*loss C Q P a + 4*P

theorem budget_polynomial {C Q : ℝ} (hc : 0 ≤ C) (hq : 0 ≤ Q)
    {A : ℝ → ℝ} (ha : PolynomialBound A) :
    PolynomialBound (fun x => budget C Q x (A x)) := by
  have h := PolynomialBound.id_bound
  have hv : 0 ≤ unitVolume := measureReal_nonneg
  have hr : PolynomialBound (fun x => radius x (A x)) :=
    ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 200000)).mul h).mul (ha.pow 2)
  have hu : PolynomialBound (fun x : ℝ => 16*Q*(10*x)) :=
    (PolynomialBound.constant (by positivity : 0 ≤ 16*Q)).mul
      ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 10)).mul h)
  have hl : PolynomialBound (fun x => loss C Q x (A x)) :=
    ((PolynomialBound.constant hc).mul (ha.pow 2)).add
      (((PolynomialBound.constant hv).mul (hr.pow 3)).mul (hu.pow 2))
  exact (hr.add ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 3)).mul hl)).add
    ((PolynomialBound.constant (by norm_num : (0:ℝ) ≤ 4)).mul h)

theorem budget_bounds {C Q P a : ℝ} (hc : 1 ≤ C) (hp : 4 ≤ P)
    (_ha : 100*(1+(10*P)^2) ≤ a) :
    radius P a ≤ budget C Q P a ∧ 3*loss C Q P a ≤ budget C Q P a ∧
    4*P ≤ budget C Q P a := by
  have hh : 0 ≤ radius P a := by unfold radius; positivity
  have hv : 0 ≤ unitVolume := measureReal_nonneg
  have hl : 0 ≤ loss C Q P a := by unfold loss; positivity
  unfold budget
  exact ⟨by linarith,by linarith,by linarith⟩

/-- A fixed compact regular observation set works for every sufficiently late
time, including the top if it belongs to the interval. -/
def RegularEnergy (u : Velocity) (J : Set ℝ) (P s K : ℝ) : Prop :=
  ∃ E : Set Space, IsCompact E ∧ E ⊆ annulus 0 1 K ∧
    ∀ t : ℝ, -(1/(4*P)) ≤ t → t ≤ 0 → Icc s t ⊆ J →
    (∀ x ∈ E, ∀ y ∈ ball x 1, ‖u t y‖ + √(gradSq (u t) y) ≤ K) ∧
    exp (-K) ≤ energy (u t) E

theorem recover_epoch (cut : SmoothCutoffs) (hbox : BoxEstimate) :
    ∃ (b : ℝ) (K : ℝ → ℝ), 0 < b ∧ PolynomialBound K ∧
    ∀ (u : Velocity) (p : Pressure) (J : Set ℝ) (P s μ : ℝ) (D : Finset Site),
      Solution u p univ J → epoch u J μ P s D → μ ≤ b → μ ≤ 1 →
      (∃ k ∈ D, ‖point k‖ ≤ 12) → 4*P ≤ K P ∧ RegularEnergy u J P s (K P) := by
  obtain ⟨Q,hQ,hcut⟩ := cut
  obtain ⟨b,C,A,hb,hC,hA,hbox⟩ := hbox
  refine ⟨b,fun P => budget C Q P (A P),hb,budget_polynomial
    (by linarith) (by linarith) hA,?_⟩
  intro u p J P s μ D hu he hμ hμ' hsite
  obtain ⟨ha,k,_,hclear,hann,hend⟩ := hbox u p J P s μ D hu he hμ hsite
  let a := A P
  let R := radius P a
  let H := loss C Q P a
  let K := budget C Q P a
  have hp := he.1
  have hP : 0 < P := by linarith
  have ha' : 0 < a := by unfold a; nlinarith
  have hr : 0 < R := by unfold R radius; positivity
  have hs : region k a ⊆ annulus 0 1 R := by
    intro y hy
    obtain ⟨z,hz,hd⟩ := region_mem hy
    exact hann z hz y hd
  obtain ⟨χ,hχ,hcomp,hplateau,hsub⟩ := region_cutoff hcut hs
  obtain ⟨hrk,hhk,hpk⟩ := budget_bounds (Q := Q) hC hp ha
  refine ⟨hpk,tsupport χ,hcomp,(fun _ h => ⟨(hsub h).1,(hsub h).2.trans_le hrk⟩),?_⟩
  intro t ht ht' hj
  have hst : s ≤ t := by linarith [he.2.2.1]
  have htj := hj (right_mem_Icc.mpr hst)
  have hv : ContDiff ℝ ∞ (u t) := by
    apply contDiffOn_univ.mp
    exact hu.velocity.comp (show ContDiff ℝ ∞ (fun x : Space => (t,x)) by fun_prop).contDiffOn
      (fun _ _ => ⟨htj,trivial⟩)
  have hg (x : Space) (hx : x ∈ region k a) :
      ‖u t x‖ ≤ μ ∧ √(gradSq (u t) x) + jet u 2 t x ≤ P := by
    obtain ⟨z,hz,hx'⟩ := region_mem hx
    exact good_region he hclear htj hst hz hx'
  constructor
  · intro x hx y hy
    obtain ⟨z,hz,hx'⟩ := region_mem (hχ.supp hx)
    have hfar : ∀ l ∈ D, ∀ w ∈ unitCube l, 10 ≤ dist y w := by
      intro l hl w hw
      have hdist := hclear z hz l hl w hw
      have hxy := mem_ball.mp hy
      rw [dist_comm] at hxy hx'
      linarith [dist_triangle (shifted (point k) z) x y,
        dist_triangle (shifted (point k) z) y w]
    obtain ⟨h₁,h₂⟩ := he.2.2.2.2.1 t htj hst y hfar
    unfold jet at h₂
    linarith [norm_nonneg (iteratedFDeriv ℝ 2 (u t) y)]
  · have hcost : volume.real (tsupport χ) * (16*Q*(10*P))^2 ≤ exp H := by
      have hl : 0 ≤ C*a^2 := by positivity
      have hm := mul_le_mul_of_nonneg_right (support_volume hr hsub) (sq_nonneg (16*Q*(10*P)))
      have h₁ : volume.real (tsupport χ)*(16*Q*(10*P))^2 ≤ H := by
        exact hm.trans (le_add_of_nonneg_left hl)
      linarith [add_one_le_exp H]
    have hlow : exp (-H) ≤ energy (curl (u t)) (movedBox k a) := by
      have h₀ := hend t ht ht' hj
      have h₁ : C*a^2 ≤ H := by
        have hv' : 0 ≤ unitVolume := measureReal_nonneg
        change C*a^2 ≤ C*a^2 + unitVolume * R^3 * (16*Q*(10*P))^2
        exact le_add_of_nonneg_right (by positivity)
      apply (exp_le_exp.mpr (neg_le_neg h₁)).trans
      rw [← moved_energy]
      unfold boxField reverseField vorticity at h₀
      simpa only [sub_zero] using h₀
    apply (exp_le_exp.mpr (by linarith : -K ≤ -3*H)).trans
    refine recover hχ hQ hv hcomp (moved_measurable k a) hplateau ?_ hlow hcost
    intro x hx
    have h := (hg x hx).2
    unfold jet at h
    have hd := smooth_second isOpen_univ hu htj (mem_univ x)
    linarith [curl_grad_norm hd,curl_norm (u t) x,sqrt_nonneg (gradSq (u t) x),
      norm_nonneg (iteratedFDeriv ℝ 2 (u t) x)]

end Propagation
end CriticalFlow
