-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.TraceScale
public import CriticalFlow.TailCompare

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real Propagation

theorem scaled_tail {T r a : ℝ} (ha : 0 < a) (hr : 0 < r)
    {u : Velocity} {p : Pressure} (hs : T-r^2 ∈ Ico 0 T)
    (hu : ClassicalFlow u p (Ico 0 T)) (x : Space) :
    tailEnergy (rescale u x T r (-1)) a ≤ tail u T a r := by
  have h : Measurable (u (T-r^2)) := (hu.smooth_at hs).continuous.measurable
  have h' : Measurable (dilate (u (T-r^2)) x r) := by
    unfold dilate
    fun_prop
  have hsub : {z | a / r < ‖u (T-r^2) z‖} ⊆ {z | a/(2*r) < ‖u (T-r^2) z‖} := by
    intro z hz
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left ha.le hr (by linarith)) hz
  have hi := (hu.l2_at hs).norm.integrable_sq
  unfold rescale tailEnergy tail
  rw [mul_neg_one,← sub_eq_add_neg]
  rw [scaled_energy _ _ hr (measurableSet_lt measurable_const h'.norm)
    (measurableSet_lt (measurable_const (a := a/r)) h.norm) (by
      intro y
      simp only [mem_ofPred_eq,norm_dilate _ _ hr,div_lt_iff₀ hr]
      rw [mul_comm])]
  exact div_le_div_of_nonneg_right
    (setIntegral_mono_set hi.integrableOn (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall fun _ => @hsub _)) hr.le

theorem normalized_persistence (compact : LocalCompactness)
    {a C M : ℝ} (hC : 0 < C) (hM : 2 ≤ M) (hbefore : BeforeTrace a C)
    {u : Velocity} {p : Pressure} {v : Space → Space}
    (hu : ClassicalFlow u p (Ico (-1) 0)) (htail : tailEnergy (u (-1)) a ≤ M)
    (hsing : singular u univ (Ico (-1) 0) 0 0) (hv : weakTrace u 0 v) :
    ∀ t ∈ Icc (-(M^C)⁻¹) 0, exp (-(M^C)) ≤
      energy (if t = 0 then v else u t) (annulus 0 (1/2) (M^C)) := by
  let K := M^C
  have hk : 1 ≤ K := one_le_rpow (by linarith : 1 ≤ M) hC.le
  have hk' : 0 < K := by linarith
  have hi : Ico (-K⁻¹) 0 ⊆ Ico (-1) (0:ℝ) :=
    Ico_subset_Ico (neg_le_neg (inv_le_one_of_one_le₀ hk)) le_rfl
  obtain ⟨E,hE,hsub,h⟩ := hbefore M hM u p hu htail hsing
  have hlast := trace_energy compact (K := K) (L := exp (-K))
    (neg_lt_zero.mpr (inv_pos.mpr hk')) hu (Ioo_subset_Ico_self.trans hi) hv hE
    (fun s hs => h s (Ioo_subset_Ico_self hs))
  intro t ht
  have hboth : MemLp (if t = 0 then v else u t) 2 volume ∧
      exp (-K) ≤ energy (if t = 0 then v else u t) E := by
    split_ifs with ht'
    · exact ⟨hv.1,hlast⟩
    · have hm : t ∈ Ico (-K⁻¹) 0 := ⟨ht.1,lt_of_le_of_ne ht.2 ht'⟩
      exact ⟨hu.l2_at (hi hm),(h t hm).1⟩
  refine hboth.2.trans (setIntegral_mono_set hboth.1.norm.integrable_sq.integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) ?_)
  exact Eventually.of_forall fun _ hx => ⟨lt_trans (by norm_num) (hsub hx).1,(hsub hx).2⟩

/-- Corollary 4.2 from the uniform earlier-time energy on the fixed set,
with a common L² trace and the correct physical normalization. -/
theorem persistence_of_before (compact : LocalCompactness) (en : EnergyInequality)
    (bal : WeakBalance) (density : HelmholtzDensity) (weak : WeakCompactness)
    (sc : ClassicalScaling) {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hbefore : BeforeTrace a C) : Persistence a := by
  refine ⟨C,hC,?_⟩
  intro T hT u p hu x hsing
  obtain ⟨v,hv⟩ := trace_exists en bal density weak hT hu
  refine ⟨v,hv,?_⟩
  intro r hr hrT
  have hr2 : r^2 ≤ T := by nlinarith [sq_sqrt hT.le]
  have hs : T-r^2 ∈ Ico 0 T := ⟨sub_nonneg.mpr hr2,sub_lt_self _ (by positivity)⟩
  have hh := sc u p _ (Ico (-1) 0) hu ordConnected_Ico ordConnected_Ico
    (by rw [interior_Ico]; exact nonempty_Ioo.mpr (by norm_num)) x T r hr (by
      intro s hs'
      constructor
      · linarith [mul_le_mul_of_nonneg_left hs'.1 (sq_nonneg r)]
      · exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) hs'.2))
  let M := 2 + tail u T a r
  let K := M^C
  have hM : 2 ≤ M := le_add_of_nonneg_right (tail_nonneg u T a hr.le)
  have hk : 0 < K := rpow_pos_of_pos (by linarith) _
  have hnorm := normalized_persistence compact hC hM hbefore hh
    ((scaled_tail ha hr hs hu x).trans (le_add_of_nonneg_left (by norm_num)))
    (singular_scale hsing hr) (trace_scale hv hr x)
  change ∀ t ∈ Icc (T-r^2/K) T, r * exp (-K) ≤
    energy (if t = T then v else u t) (annulus x (r/2) (K*r))
  intro t ht
  let s := (t-T)/r^2
  have hst : s ∈ Icc (-K⁻¹) 0 := by
    constructor
    · unfold s
      rw [le_div_iff₀ (by positivity)]
      have h₁ := ht.1
      rw [div_eq_mul_inv] at h₁
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) (sq_nonneg r)
  have h := hnorm s hst
  have heq : (if s = 0 then dilate v x r else rescale u x T r s) =
      dilate (if t = T then v else u t) x r := by
    have hs' : s = 0 ↔ t = T := by unfold s; simp [div_eq_zero_iff,hr.ne',sub_eq_zero]
    have htime : T+r^2*s = t := by unfold s; field_simp; ring
    by_cases he : t = T
    · rw [ite_eq_left (hs'.mpr he),ite_eq_left he]
    · rw [ite_eq_right (mt hs'.mp he),ite_eq_right he,rescale,htime]
  rw [heq,scaled_annulus _ _ hr,show 1/2*r = r/2 by ring,le_div_iff₀ hr,mul_comm] at h
  exact h

end CriticalFlow
