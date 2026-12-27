-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.CurlGreen

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Propagation

def testCurl (χ : Space → ℝ) (v : Space → Space) := fun x => χ x • curl v x

theorem curl_small {v : Space → Space} {χ : Space → ℝ} {C P : ℝ} {x : Space}
    {U : Set Space} (h : Cutoff U χ C) (hc : 1 ≤ C)
    (hv : ContDiff ℝ ∞ v)
    (hb : ‖curl v x‖ + √(gradSq (curl v) x) ≤ P) :
    ‖curl (testCurl χ v) x‖ ≤ 16*C*P := by
  have hp : 0 ≤ P := le_trans (by positivity) hb
  have hC : 0 ≤ C := by linarith
  have hdx (i : Fin 3) : ‖dx (testCurl χ v) i x‖ ≤ 2*C*P := by
    unfold testCurl
    rw [dx_product h.smooth (curl_smooth hv)]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (h.range x).1]
    have h₁ := mul_le_mul_of_nonneg_right (h.range x).2 (norm_nonneg (dx (curl v) i x))
    have h₂ := mul_le_mul_of_nonneg_right (h.first i x) (norm_nonneg (curl v x))
    have h₃ := dx_le_grad (curl v) i x
    nlinarith [mul_le_mul_of_nonneg_left hb hC,sqrt_nonneg (gradSq (curl v) x)]
  have hgrad : √(gradSq (testCurl χ v) x) ≤ 4*C*P := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ ∑ _i : Fin 3, (2*C*P)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hdx i) _
      _ ≤ _ := by simp; nlinarith [sq_nonneg (C*P)]
  linarith only [curl_norm (testCurl χ v) x,hgrad]

/-- Pointwise Young inequality with a free parameter. -/
private theorem young_point (u v : Space) (δ : ℝ) (hδ : 0 ≤ δ) {B : ℝ} (hb : ‖v‖ ≤ B) :
    2*δ * inner ℝ u v ≤ ‖u‖^2 + δ^2*B^2 := by
  have h := (le_abs_self (inner ℝ u v)).trans (abs_real_inner_le_norm u v)
  have h₁ := mul_le_mul_of_nonneg_left hb (norm_nonneg u)
  linarith only [mul_le_mul_of_nonneg_left (h.trans h₁) hδ,sq_nonneg (‖u‖-δ*B)]

private theorem young_integral {u v : Space → Space} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v)
    (δ : ℝ) (hδ : 0 ≤ δ) {B : ℝ} (hb : ∀ x ∈ tsupport v, ‖curl v x‖ ≤ B) :
    2*δ * (∫ x, inner ℝ (u x) (curl v x)) ≤
      energy u (tsupport v) + δ^2*(volume.real (tsupport v)*B^2) := by
  have hK : IsCompact (tsupport v) := hs
  have h₁ := ((hu.inner ℝ (curl_smooth hv)).continuous).continuousOn.integrableOn_compact
    (μ := volume) hK
  have h₂ : IntegrableOn (fun x => ‖u x‖^2) (tsupport v) volume :=
    (hu.continuous.norm.pow 2).continuousOn.integrableOn_compact hK
  have h₃ : IntegrableOn (fun _ : Space => δ^2*B^2) (tsupport v) volume :=
    integrableOn_const (hs := hK.measure_lt_top.ne)
  have h₄ : IntegrableOn (fun x => ‖u x‖^2 + δ^2*B^2) (tsupport v) volume := by
    simpa only [Pi.add_def] using h₂.add h₃
  have he : (∫ x in tsupport v, inner ℝ (u x) (curl v x)) =
      ∫ x, inner ℝ (u x) (curl v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : curl v x = 0 := by
      ext i
      fin_cases i <;> simp [curl,dx,fderiv_of_notMem_tsupport ℝ hx]
    simp [hz]
  rw [← he,← integral_const_mul]
  refine le_trans (setIntegral_mono_on (h₁.const_mul _) h₄ hK.measurableSet
    (fun x hx => young_point _ _ δ hδ (hb x hx))) ?_
  rw [integral_add h₂ h₃,setIntegral_const,smul_eq_mul,energy]
  exact le_of_eq (by ring)

theorem recover {v : Space → Space} {χ : Space → ℝ} {C P H : ℝ} {U E : Set Space}
    (h : Cutoff U χ C) (hc : 1 ≤ C) (hv : ContDiff ℝ ∞ v)
    (hK : IsCompact (tsupport χ)) (hE : MeasurableSet E) (he : ∀ x ∈ E, χ x = 1)
    (hb : ∀ x ∈ U, ‖curl v x‖ + √(gradSq (curl v) x) ≤ P)
    (hl : exp (-H) ≤ energy (curl v) E)
    (hcost : volume.real (tsupport χ) * (16*C*P)^2 ≤ exp H) :
    exp (-3*H) ≤ energy v (tsupport χ) := by
  let f := testCurl χ v
  have hsub : tsupport f ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    change χ x ≠ 0
    intro h₀
    exact hx (by simp [f,testCurl,h₀])
  have hf : ContDiff ℝ ∞ f := h.smooth.smul (curl_smooth hv)
  have hs : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) hsub
  have hi : Integrable (fun x => inner ℝ (f x) (curl v x)) volume := by
    apply ((hf.inner ℝ (curl_smooth hv)).continuous).integrable_of_hasCompactSupport
    rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hs] with x hx
    simp [hx]
  have heq : energy (curl v) E = ∫ x in E, inner ℝ (f x) (curl v x) := by
    apply setIntegral_congr_fun hE
    intro x hx
    simp [f,testCurl,he x hx]
  have hnn (x : Space) : 0 ≤ inner ℝ (f x) (curl v x) := by
    simp only [f,testCurl,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact mul_nonneg (h.range x).1 (sq_nonneg _)
  have h₁ := hl.trans (heq.le.trans
    (setIntegral_le_integral hi (Eventually.of_forall hnn)))
  rw [CurlGreen.pairing hf hv hs] at h₁
  have h₂ := young_integral hv hf hs (exp (-2*H)) (exp_pos _).le
    (fun x hx => curl_small h hc hv (hb x (h.supp (hsub hx))))
  have h₃ : energy v (tsupport f) ≤ energy v (tsupport χ) :=
    setIntegral_mono_set ((hv.continuous.norm.pow 2).continuousOn.integrableOn_compact hK)
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall fun _ => @hsub _)
  have h₄ := (mul_le_mul_of_nonneg_right (measureReal_mono hsub hK.measure_lt_top.ne)
    (sq_nonneg (16*C*P))).trans hcost
  have hh₁ : exp (-2*H)*exp (-H) = exp (-3*H) := by rw [← exp_add]; congr 1; ring
  have hh₂ : exp (-2*H)^2 * exp H = exp (-3*H) := by
    rw [← exp_natCast_mul,← exp_add]; congr 1; push_cast; ring
  linarith only [mul_le_mul_of_nonneg_left h₁ (exp_pos (-2*H)).le,
    h₂,h₃,mul_le_mul_of_nonneg_left h₄ (sq_nonneg (exp (-2*H))),hh₁,hh₂]

end Propagation
end CriticalFlow
