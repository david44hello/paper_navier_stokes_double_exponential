-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Appendix.Caloric

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Interior

open Real

lemma pderiv_add {U : Set Space} (ho : IsOpen U) {f g : Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ∀ (α : Index) {x : Space}, x ∈ U →
      pderivE α (fun y => f y + g y) x = pderivE α f x + pderivE α g x
  | [], _, _ => rfl
  | i::α, x, hx => by
    have he : pderivE α (fun y => f y + g y) =ᶠ[𝓝 x]
        (fun y => pderivE α f y + pderivE α g y) := by
      filter_upwards [ho.mem_nhds hx] with y hy using pderiv_add ho hf hg α hy
    rw [pderivE_cons,(eventuallyEq_dx he i).eq_of_nhds]
    exact dx_add (((contDiffOn_pderivE ho hf α).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)) (((contDiffOn_pderivE ho hg α).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)) i

lemma sum_reg {U : Set Space} (ho : IsOpen U) {f g : Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {k : ℕ} {B D : ℝ} {h : Prop} (hf' : Reg f U k B h) (hg' : Reg g U k D h) :
    Reg (fun y => f y + g y) U k (B+D) h := by
  intro α hα x hx
  have ha := hf' α hα x hx
  have hb := hg' α hα x hx
  rw [pderiv_add ho hf hg α hx]
  refine ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1),?_⟩
  intro h' y hy
  rw [pderiv_add ho hf hg α hy,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha.2 h' y hy) (hb.2 h' y hy))

lemma reg_size {u : Velocity} {R B : ℝ} {k : ℕ} {h : Prop} (hu : VecReg u R k B h)
    {t : ℝ} (ht : t ∈ times R) {x : Space} (hx : x ∈ space R) :
    ‖u t x‖ ≤ 3*B := by
  calc
    _ = ‖∑ i : Fin 3, (u t x i) • direction i‖ := congrArg norm (space_eq_sum_direction _)
    _ ≤ ∑ i : Fin 3, ‖(u t x i) • direction i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs,norm_direction,mul_one]
      exact (hu t ht i [] (by simp) x hx).1
    _ = _ := by simp

/-- Either pass from bounded derivatives to the half exponent, or from
the half exponent to one additional bounded derivative. Each operation
takes place with its own spatial cutoff and a fresh linear solution. -/
theorem improve (H : InteriorInputs) {r R B : ℝ}
    (hr : 0 < r) (hlt : r < R) (hR : R < 1) (hb : 0 < B)
    {k j : ℕ} {h h' : Prop} (step : (j = k ∧ h') ∨ (j = k+1 ∧ h ∧ ¬ h')) :
    ∃ N : ℝ, 0 < N ∧ ∀ (u : Velocity) (p : Pressure),
      Solution u p (space 1) (times 1) → VecReg u R k B h → VecReg u r j N h' := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hlt
  have hp := hr.trans hρ
  have hp' := hr.trans hlt
  obtain ⟨D,hd,loc⟩ := localize H.cutoff hp hρ' hR k hb
  obtain ⟨C,hc,hK⟩ := common_kernel
  let L := potCost C D
  have hl : 0 < L := by unfold L potCost; positivity
  obtain ⟨N,hn,hrem⟩ := homogeneous_reg H.mean H.curl H.elliptic hr hρ
    (by positivity : 0 < 3*B + 3*L) j
  refine ⟨N+L,by positivity,?_⟩
  intro u p hu hu'
  obtain ⟨F,hF⟩ := loc u hu.velocity h hu'
  obtain ⟨w,q,hw⟩ := H.stokes R hp' hR F hF.sm hF.supp
  have hW : VecReg w R j L h' := by
    rcases step with ⟨rfl,h₁⟩|⟨rfl,h₁,h₂⟩
    · have he : h' = True := eq_true h₁
      rw [he]
      exact stokes_half hc hK hp' hR hd hF hw
    · have he : h' = False := eq_false h₂
      rw [he]
      have ht : h = True := eq_true h₁
      rw [ht] at hF
      exact stokes_next hc hK hp' hR hd hF hw
  have hv := subtract_stokes hp hρ' hR hu hF hw
  have hv' : VecReg (u-w) r j N True := by
    apply hrem _ _ hv
    intro s hs y hy
    have hs' := times_mono hp hρ'.le hs
    have hy' := ball_subset_ball hρ'.le hy
    exact (norm_sub_le (u s y) (w s y)).trans
      (add_le_add (reg_size hu' hs' hy') (reg_size hW hs' hy'))
  have hs : smooth (u-w) (space r) (times r) := hv.sm.mono
    (prod_mono (times_mono hr hρ.le) (ball_subset_ball hρ.le))
  have ht : smooth w (space r) (times r) := hw.velocity.mono
    (prod_mono (times_mono hr hlt.le) (subset_univ _))
  intro t ht' i
  have hev := reg_mono (hv' t ht' i) (Subset.refl _) le_rfl le_rfl
    (show h' → True from fun _ => trivial)
  have hew := reg_mono (hW t (times_mono hr hlt.le ht') i)
    (ball_subset_ball hlt.le) le_rfl le_rfl (fun h => h)
  have he : component u i t =
      fun y => component (u-w) i t y + component w i t y := by
    funext y
    simp [component]
  rw [he]
  exact sum_reg isOpen_ball (smooth_slice_contDiffOn (component_smooth hs i) ht')
    (smooth_slice_contDiffOn (component_smooth ht i) ht') hev hew

theorem unit_derivatives (H : InteriorInputs) {A : ℝ} (ha : 0 < A) :
    ∀ k : ℕ, ∀ r : ℝ, 0 < r → r < 1 →
    ∃ B : ℝ, 0 < B ∧ ∀ (u : Velocity) (p : Pressure), Solution u p (space 1) (times 1) →
      (∀ t ∈ times 1, ∀ x ∈ space 1, ‖u t x‖ ≤ A) → VecReg u r k B False
  | 0, r, hr, hr' => by
    refine ⟨A,ha,?_⟩
    intro u p _ hu t ht i α hα x hx
    have he : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    exact ⟨(abs_coord_le_norm (u t x) i).trans (hu t (times_mono hr hr'.le ht)
      x (ball_subset_ball hr'.le hx)),fun h => h.elim⟩
  | k+1, r, hr, hr' => by
    obtain ⟨ρ,hρ,hρ'⟩ := exists_between hr'
    obtain ⟨R,hR,hR'⟩ := exists_between hρ'
    obtain ⟨B,hb,hB⟩ := unit_derivatives H ha k R ((hr.trans hρ).trans hR) hR'
    obtain ⟨D,hd,hD⟩ := improve H (hr.trans hρ) hR hR' hb
      (k := k) (j := k) (h := False) (h' := True) (Or.inl ⟨rfl,trivial⟩)
    obtain ⟨L,hl,hL⟩ := improve H hr hρ hρ' hd
      (k := k) (j := k+1) (h := True) (h' := False) (Or.inr ⟨rfl,trivial,id⟩)
    exact ⟨L,hl,fun u p hu hb' => hL u p hu (hD u p hu (hB u p hu hb'))⟩

end Interior
end CriticalFlow
