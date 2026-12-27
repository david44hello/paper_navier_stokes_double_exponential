-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Appendix.Kernel

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Interior

open Real

lemma times_mono {R r : ℝ} (hr : 0 < r) (hlt : r ≤ R) : times r ⊆ times R :=
  Ioo_subset_Ioo_left (by nlinarith : -(R^2) ≤ -(r^2))

def VecReg (u : Velocity) (R : ℝ) (k : ℕ) (B : ℝ) (h : Prop) :=
  ∀ s ∈ times R, ∀ i : Fin 3, Reg (component u i s) (space R) k B h

lemma reg_mono {f U k B h} (hf : Reg f U k B h)
    {V : Set Space} {C : ℝ} {m : ℕ} {g : Prop}
    (hsub : V ⊆ U) (hC : B ≤ C) (hm : m ≤ k) (hg : g → h) : Reg f V m C g := by
  intro α hα x hx
  obtain ⟨h₁,h₂⟩ := hf α (hα.trans hm) x (hsub hx)
  exact ⟨h₁.trans hC,fun h' y hy => (h₂ (hg h') y (hsub hy)).trans
    (mul_le_mul_of_nonneg_right hC (by positivity))⟩

lemma list_bound {ι : Type} (l : List ι) (f : ι → ℝ) {M : ℝ} (hf : ∀ a ∈ l, |f a| ≤ M) :
    |(l.map f).sum| ≤ l.length*M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm ((l.length:ℝ)*M)]
    exact (abs_add_le _ _).trans (add_le_add (hf a (by simp)) (ih (fun i hi => hf i (by simp [hi]))))

lemma list_difference {ι : Type} (l : List ι) (f g : ι → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map (fun i => f i - g i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,← ih]; ring

def productCost (k : ℕ) (B D : ℝ) := (2:ℝ)^k * (2*B*D)

theorem product_reg {U : Set Space} (ho : IsOpen U) {f g : Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {k : ℕ} {B D : ℝ} {h : Prop} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hf' : Reg f U k B h) (hg' : Reg g U k D h) :
    Reg (fun y => f y*g y) U k (productCost k B D) h := by
  intro α hα x hx
  have hlen : ((splits α).length:ℝ) ≤ (2:ℝ)^k := by
    rw [length_splits,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hα
  rw [pderivE_mul_of_isOpen ho hf hg α hx]
  constructor
  · refine (list_bound _ _ (M := 2*B*D) ?_).trans
      (mul_le_mul_of_nonneg_right hlen (by positivity))
    intro p hp
    have hlen' := mem_splits_length hp
    rw [abs_mul]
    exact (mul_le_mul (hf' p.1 (by omega) x hx).1 (hg' p.2 (by omega) x hx).1
      (abs_nonneg _) hb).trans (by linarith [mul_nonneg hb hd])
  intro hh y hy
  rw [pderivE_mul_of_isOpen ho hf hg α hy,list_difference,productCost,mul_assoc]
  refine (list_bound _ _ (M := 2*B*D * ‖x-y‖^(1/2:ℝ)) ?_).trans
    (mul_le_mul_of_nonneg_right hlen (by positivity))
  intro p hp
  have hlen' := mem_splits_length hp
  have hf₁ := hf' p.1 (by omega) x hx
  have hf₂ := hf' p.1 (by omega) y hy
  have hg₁ := hg' p.2 (by omega) x hx
  let u := pderivE p.1 f
  let v := pderivE p.2 g
  change |u x*v x - u y*v y| ≤ _
  rw [show u x*v x - u y*v y = (u x-u y)*v x + u y*(v x-v y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hf₁.2 hh y hy) hg₁.1 (abs_nonneg _) (by positivity))
    (mul_le_mul hf₂.1 (hg₁.2 hh y hy) (abs_nonneg _) hb)).trans_eq (by ring)

structure LocalTensor (u : Velocity) (F : Tensor) (r R : ℝ) (k : ℕ) (B : ℝ) (h : Prop) : Prop where
  sm : ∀ m l, smooth (F m l) univ (times 1)
  supp : ∀ m l, ∀ s ∈ times 1, ∀ x ∉ space R, F m l s x = 0
  eq : ∀ m l, ∀ s ∈ times R, ∀ x ∈ space r, F m l s x = u s x l * u s x m
  reg : ∀ m l, ∀ s ∈ times R, Reg (F m l s) univ k B h

lemma component_smooth {u : Velocity} {U : Set Space} {I : Set ℝ}
    (hu : smooth u U I) (i : Fin 3) : smooth (component u i) U I :=
  ((contDiffOn_piLp 2).1 hu) i

theorem localize (cut : SpatialCutoff) {r R : ℝ} (hr : 0 < r) (hlt : r < R) (hR : R < 1)
    (k : ℕ) {B : ℝ} (hb : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (u : Velocity), smooth u (space 1) (times 1) →
      ∀ h : Prop, VecReg u R k B h → ∃ F : Tensor, LocalTensor u F r R k D h := by
  have hp : 0 < productCost k B B := by unfold productCost; positivity
  obtain ⟨χ,D,hd,hsupp,hχ,H⟩ := cut r R hr hlt hR k _ hp
  refine ⟨D,hd,?_⟩
  intro u hu h hu'
  let f (m l : Fin 3) : Scalar := fun s x => u s x l * u s x m
  have hs (m : Fin 3) : smooth (component u m) (space R) (times 1) :=
    (component_smooth hu m).mono (prod_mono Subset.rfl (ball_subset_ball hR.le))
  have hF (m l : Fin 3) := H (f m l) ((hs l).mul (hs m))
  refine ⟨fun m l s x => χ x * f m l s x, fun m l => (hF m l).1,?_,?_,?_⟩
  · intro m l s _ x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@hsupp x) hx),zero_mul]
  · intro m l s _ x hx
    simp [f,hχ x hx]
  · intro m l s hst
    have ht := times_mono (hr.trans hlt) hR.le hst
    exact (hF m l).2 s ht h (product_reg isOpen_ball (smooth_slice_contDiffOn (hs l) ht)
      (smooth_slice_contDiffOn (hs m) ht) hb.le hb.le (hu' _ hst l) (hu' _ hst m))

end Interior
end CriticalFlow
