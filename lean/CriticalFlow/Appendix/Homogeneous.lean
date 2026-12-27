-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Appendix.Stokes
public import CriticalFlow.Vorticity

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Interior

open Real

open PressureAnalysis

structure Homogeneous (v : Velocity) (pressure : Pressure) (r : ℝ) : Prop where
  sm : smooth v (space r) (times r)
  pr : smooth pressure (space r) (times r)
  div : ∀ t ∈ times r, ∀ x ∈ space r, divV (v t) x = 0
  heat : ∀ t ∈ times r, ∀ x ∈ space r, forwardHeat v t x = grad (pressure t) x

theorem tensor_identity {u : Velocity} {F : Tensor} {r R B : ℝ} {k : ℕ} {h : Prop}
    (loc : LocalTensor u F r R k B h) {t : ℝ} (ht : t ∈ times R)
    {x : Space} (hx : x ∈ space r) :
    divTensor F t x = divOuter (u t) (u t) x := by
  ext i
  change ∑ j, dx (F i j t) j x = ∑ j, dx (fun z => u t z j * u t z i) j x
  apply Finset.sum_congr rfl
  intro j _
  have he : F i j t =ᶠ[𝓝 x] (fun y => u t y j * u t y i) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using loc.eq i j t ht y hy
  exact dx_congr_nhds he j

lemma dt_smooth {u : Velocity} {r t : ℝ} {x : Space}
    (hu : smooth u (space r) (times r)) (ht : t ∈ times r) (hx : x ∈ space r) :
    DifferentiableAt ℝ (fun s => u s x) t :=
  ((smooth_contDiffAt isOpen_ball isOpen_Ioo hu ht hx).comp t
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

theorem subtract_stokes {u w : Velocity} {p q : Pressure} {F : Tensor}
    {r R B : ℝ} {k : ℕ} {h : Prop} (hr : 0 < r) (hlt : r < R) (hR : R < 1)
    (hu : Solution u p (space 1) (times 1))
    (loc : LocalTensor u F r R k B h) (hw : StokesPotential F R w q) :
    Homogeneous (u-w) (q-p) r := by
  have h₁ := times_mono hr (hlt.trans hR).le
  have h₂ := times_mono hr hlt.le
  have h₃ : space r ⊆ space 1 := ball_subset_ball (hlt.trans hR).le
  have hus : smooth u (space r) (times r) := hu.velocity.mono (prod_mono h₁ h₃)
  have hws : smooth w (space r) (times r) :=
    hw.velocity.mono (prod_mono h₂ (subset_univ _))
  have hps : smooth p (space r) (times r) := hu.pressure.mono (prod_mono h₁ h₃)
  have hqs : smooth q (space r) (times r) :=
    hw.pressure.mono (prod_mono h₂ (subset_univ _))
  refine ⟨hus.sub hws,hqs.sub hps,?_,?_⟩
  · intro t ht x hx
    have hu' := smooth_slice_contDiffAt isOpen_ball isOpen_Ioo hus ht hx
    have hw' := smooth_slice_contDiffAt isOpen_ball isOpen_Ioo hws ht hx
    exact (divV_sub (hu'.differentiableAt (by simp)) (hw'.differentiableAt (by simp))).trans
      (by rw [hu.solenoidal t (h₁ ht) x (h₃ hx),hw.div t (h₂ ht) x,sub_zero])
  intro t ht x hx
  have hu' := smooth_slice_contDiffAt isOpen_ball isOpen_Ioo hus ht hx
  have hw' := smooth_slice_contDiffAt isOpen_ball isOpen_Ioo hws ht hx
  have hp' := smooth_slice_contDiffAt isOpen_ball isOpen_Ioo hps ht hx
  have hq' := smooth_slice_contDiffAt isOpen_ball isOpen_Ioo hqs ht hx
  have hdu := hu'.differentiableAt (by simp)
  have he := tensor_identity loc (h₂ ht) hx
  rw [divOuter_eq_fderiv hdu hdu (hu.solenoidal t (h₁ ht) x (h₃ hx))] at he
  have hmu := hu.momentum t ((show IsOpen (times 1) from isOpen_Ioo).interior_eq.symm ▸
    h₁ ht) x (h₃ hx)
  have hmw := hw.pde t (h₂ ht) x
  rw [he] at hmw
  change deriv (fun s => u s x - w s x) t - lap (fun y => u t y - w t y) x =
    grad (fun y => q t y - p t y) x
  rw [deriv_fun_sub (dt_smooth hus ht hx) (dt_smooth hws ht hx),
    lap_sub (hu'.of_le (by simp)) (hw'.of_le (by simp)),
    grad_sub (hq'.differentiableAt (by simp)) (hp'.differentiableAt (by simp)),
    eq_sub_of_add_eq hmu,eq_sub_of_add_eq hmw]
  abel

theorem curl_caloric (calcC : CurlCalculus) {v : Velocity} {pressure : Pressure} {r : ℝ}
    (hv : Homogeneous v pressure r) : smooth (vorticity v) (space r) (times r) ∧
    ∀ t ∈ times r, ∀ x ∈ space r, forwardHeat (vorticity v) t x = 0 := by
  obtain ⟨hs,hc⟩ := calcC.commutes r v hv.sm
  refine ⟨hs,?_⟩
  intro t ht x hx
  have h : forwardHeat v t =ᶠ[𝓝 x] grad (pressure t) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hv.heat t ht y hy
  have he : curl (forwardHeat v t) x = curl (grad (pressure t)) x := by
    simp only [curl,dx,h.fderiv_eq]
  rw [hc t ht x hx,he]
  exact curl_grad_eq_zero ((smooth_slice_contDiffAt isOpen_ball isOpen_Ioo hv.pr ht hx).of_le
    (by simp))

end Interior
end CriticalFlow
