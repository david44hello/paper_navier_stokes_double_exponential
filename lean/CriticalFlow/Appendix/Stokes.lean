-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Appendix.Time
public import CriticalFlow.Pressure.Correction

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Interior

open Real

theorem nine (z : Fin 3 → Fin 3 → ℝ) {M : ℝ} (h : ∀ m l, |z m l| ≤ M) :
    |∑ m, ∑ l, z m l| ≤ 9*M := by
  calc
    _ ≤ ∑ m, |∑ l, z m l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin 3, ∑ _l : Fin 3, M := by
      refine Finset.sum_le_sum fun m _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun l _ => h m l
    _ = _ := by simp; ring

variable {u w : Velocity} {F : Tensor} {q : Pressure} {r R C B : ℝ} {k : ℕ} {h : Prop}

theorem good_force (loc : LocalTensor u F r R k B h) (hp : 0 < R) (hR : R < 1)
    {t : ℝ} (ht : t ∈ times R) (m l : Fin 3) {α : Index} (hα : α.length ≤ k) :
    Good (pd (F m l) α) (-(R^2)) t B := by
  intro s hs
  have hs' : s ∈ times R := ⟨hs.1,hs.2.trans ht.2⟩
  have hc := smooth_slice_contDiffOn (loc.sm m l) (times_mono hp hR.le hs')
  exact ⟨continuousOn_univ.mp (contDiffOn_pderivE isOpen_univ hc α).continuousOn,
    fun z => (loc.reg m l s hs' α hα z trivial).1⟩

theorem half_force (loc : LocalTensor u F r R k B True)
    {t : ℝ} (ht : t ∈ times R) (m l : Fin 3) {α : Index} (hα : α.length ≤ k) :
    Half (pd (F m l) α) (-(R^2)) t B :=
  fun s hs y z => (loc.reg m l s ⟨hs.1,hs.2.trans ht.2⟩ α hα y trivial).2 trivial z trivial

def potCost (C B : ℝ) := 9*(4*(C*B))

theorem stokes_half (hc : 0 < C) (hK : ∀ a m l, KernelControl (oseenKernel a m l) C)
    (hp : 0 < R) (hR : R < 1) (hb : 0 < B)
    (loc : LocalTensor u F r R k B h) (hw : StokesPotential F R w q) :
    VecReg w R k (potCost C B) True := by
  intro t ht a α hα x _
  have hd : t - -(R^2) ≤ 1 := by nlinarith [ht.2]
  have hf := fun m l => good_force loc hp hR ht m l hα
  change |pd (component w a) α t x| ≤ _ ∧ _
  rw [hw.base t ht a α x,abs_neg]
  refine ⟨nine _ (fun m l => pot_bound hc (hK a m l) ht.1 hd hb.le (hf m l) x),?_⟩
  intro _ y _
  change |pd (component w a) α t x - pd (component w a) α t y| ≤ _
  rw [hw.base t ht a α x,hw.base t ht a α y,neg_sub_neg,abs_sub_comm,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [potCost,mul_assoc 9]
  exact nine _ fun m l =>
    pot_difference hc (hK a m l) ht.1 hd hb.le (hf m l) (hw.regular t ht a m l α) y x

theorem stokes_next (hc : 0 < C) (hK : ∀ a m l, KernelControl (oseenKernel a m l) C)
    (hp : 0 < R) (hR : R < 1) (hb : 0 < B)
    (loc : LocalTensor u F r R k B True) (hw : StokesPotential F R w q) :
    VecReg w R (k+1) (potCost C B) False := by
  intro t ht a α hα x hx
  refine ⟨?_,fun h => h.elim⟩
  cases α with
  | nil => exact (stokes_half hc hK hp hR hb loc hw t ht a [] (by simp) x hx).1
  | cons i α =>
    have hk : α.length ≤ k := Nat.le_of_succ_le_succ hα
    have hd : t - -(R^2) ≤ 1 := by nlinarith [ht.2]
    change |pd (component w a) (i::α) t x| ≤ _
    rw [hw.next t ht a i α x,abs_neg]
    exact nine _ fun m l => pot_derivative hc (hK a m l) ht.1 hd hb.le
      (good_force loc hp hR ht m l hk) (half_force loc ht m l hk) x i

end Interior
end CriticalFlow
