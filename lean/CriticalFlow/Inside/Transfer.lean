-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Data

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Gaussian

/-- A vorticity interval with quantitative source and differential bounds. -/
structure Data (w : Velocity) (k : Space) (P s₁ s₂ R : ℝ) : Prop where
  sm : smooth w (ball 0 R) (Icc s₁ s₂)
  lhs : ∀ s ∈ Icc s₁ s₂, P⁻¹ ≤ energy (w s) (ball k P)
  size : ∀ s ∈ Ioo s₁ s₂, ∀ x ∈ ball (0:Space) R,
    ‖w s x‖ + Real.sqrt (gradSq (w s) x) ≤ 10*P
  op : ∀ s ∈ Ioo s₁ s₂, ∀ x ∈ ball (0:Space) R,
    ‖forwardHeat w s x‖ ≤ P*(‖w s x‖ + Real.sqrt (gradSq (w s) x))

variable {w : Velocity} {k : Space} {P s₁ s₂ T s R : ℝ}

theorem construct_test (ext : SmoothExtension) (hi : Data w k P s₁ s₂ R)
    (hp : 4 ≤ P) (ht : 0 < T) (hs : s ∈ Icc (s₁ + 2*T) (s₂ - T))
    (y : Space) (hsubR : closedBall y (100*(2+P+dist y k)+1) ⊆ ball 0 R) :
    let D := 2 + P + dist y k
    ∃ v : Velocity, Test v P D T ∧ energy (v 0) (ball 0 1) = energy (w s) (ball y 1) := by
  let D := 2 + P + dist y k
  have hd : P ≤ D := by unfold D; linarith [dist_nonneg (x := y) (y := k)]
  have hd' : 0 < D := by linarith
  have hI : ∀ t ∈ Icc (-T) (2*T), s-t ∈ Icc s₁ s₂ := by
    intro t h
    constructor <;> linarith [hs.1,hs.2,h.1,h.2]
  have hJ : ∀ t ∈ Icc (0:ℝ) T, s-t ∈ Ioo s₁ s₂ := by
    intro t h
    constructor <;> linarith [hs.1,hs.2,h.1,h.2]
  have hspaceR (x : Space) (hx : x ∈ closedBall (0:Space) (100*D+1)) : y+x ∈ ball 0 R := by
    apply hsubR
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    rwa [mem_closedBall,dist_zero_right] at hx
  have hr := smooth_reverse (y := y) (B := closedBall 0 (100*D+1)) hi.sm hI
    hspaceR
  obtain ⟨v,hv,he⟩ := extension_on_ball ext (by linarith : -T < 2*T)
    (by positivity : 0 < 100*D+1) hr
  have hsub : Icc (0:ℝ) T ⊆ Icc (-T) (2*T) := by
    intro t h
    constructor <;> linarith [h.1,h.2]
  have hspace (t : ℝ) (ht' : t ∈ Icc 0 T) (x : Space) (hx : x ∈ closedBall 0 (100*D)) :
      v t =ᶠ[𝓝 x] reverseField w s y t := by
    have h : x ∈ ball (0:Space) (100*D+1) :=
      lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith)
    filter_upwards [isOpen_ball.mem_nhds h] with z hz
    exact he t (hsub ht') (ball_subset_closedBall hz)
  refine ⟨v,⟨hv,?_,?_⟩,?_⟩
  · intro t h x hx
    have ht' : t ∈ Ioo (-T) (2*T) := by constructor <;> linarith [h.1,h.2]
    have htime : (fun r => v r x) =ᶠ[𝓝 t] (fun r => reverseField w s y r x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with r hr
      exact he r (Ioo_subset_Icc_self hr) (closedBall_subset_closedBall (by linarith) hx)
    have hs' := hspace t h x hx
    have hder : backward v t x = backward (reverseField w s y) t x := by
      unfold backward
      rw [htime.deriv_eq,lap_congr hs']
    rw [hder,reverse_operator,norm_neg,gradSq_congr hs',shift_grad,hs'.eq_of_nhds]
    have hy := hspaceR x (closedBall_subset_closedBall (by linarith) hx)
    exact ⟨hi.op _ (hJ t h) _ hy,hi.size _ (hJ t h) _ hy⟩
  · intro t ht'
    have h : t ∈ Icc 0 T := by constructor <;> linarith [ht'.1,ht'.2]
    have hs' := Ioo_subset_Icc_self (hJ t h)
    have hx : EqOn (v t) (fun x => w (s-t) (y+x)) (ball 0 D) :=
      fun x hx => he t (hsub h) (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
    have hsub' : ball k P ⊆ ball y D := by
      intro x h
      rw [mem_ball] at h ⊢
      unfold D
      linarith [dist_triangle x k y,dist_comm y k]
    have hc : ContinuousOn (w (s-t)) (closedBall y D) := by
      exact hi.sm.continuousOn.comp
        (show Continuous (fun x : Space => (s-t,x)) by fun_prop).continuousOn
        (fun _ hz => ⟨hs',hsubR (closedBall_subset_closedBall (by change D ≤ 100*D+1; linarith) hz)⟩)
    have he' : IntegrableOn (fun x => ‖w (s-t) x‖^2) (ball y D) volume :=
      ((hc.norm.pow 2).integrableOn_compact
        (isCompact_closedBall y D)).mono_set ball_subset_closedBall
    rw [translated_energy (w := w) (s := s-t) (y := y) hx]
    exact (hi.lhs _ hs').trans (setIntegral_mono_set he'
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall fun _ => @hsub' _))
  · apply translated_energy
    intro x hx
    have h := he 0 (hsub ⟨le_rfl,ht.le⟩)
      (show x ∈ closedBall 0 (100*D+1) from
        ball_subset_closedBall (ball_subset_ball (by linarith) hx))
    simpa [reverseField] using h


private theorem polynomial_transfer {D P c C : ℝ} (hc : 0 < c)
    (hp : 4 ≤ P) (hd : P ≤ D) (hC : 8 ≤ C) (hC' : (20000/c)^2 ≤ C) :
    Real.exp (-C * D^C) ≤ Real.exp (-((D^2/((c/P^2)/20000))^2)/4) := by
  have hp' : 0 < P := by linarith
  have hd' : 1 ≤ D := by linarith
  have h₁ : D^(8:ℕ) ≤ D^C := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hd' (by norm_num; linarith)
  have h₂ : D^2/((c/P^2)/20000) ≤ 20000/c*D^4 := by
    calc
      _ = 20000/c * D^2 * P^2 := by field_simp
      _ ≤ 20000/c * D^2 * D^2 := by gcongr
      _ = _ := by ring
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow,← pow_mul] at h₃
  have h₄ := mul_le_mul hC' h₁ (by positivity) (by linarith)
  rw [exp_le_exp]
  norm_num at h₃
  linarith [sq_nonneg (D^2/((c/P^2)/20000))]

/-- Quantitative transfer on one common subinterval for all target centers.
Time is chosen before the center and is independent of its distance. -/
theorem interval_transfer (tao : Tao43) (ext : SmoothExtension) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : Velocity) (k : Space) (P s₁ s₂ R : ℝ),
      4 ≤ P → P⁻¹ ≤ s₂-s₁ → Data w k P s₁ s₂ R →
      ∃ t₃ t₄ : ℝ, s₁ ≤ t₃ ∧ t₄ ≤ s₂ ∧ P^(-C) ≤ t₄-t₃ ∧
      ∀ y : Space, closedBall y (100*(2+P+dist y k)+1) ⊆ ball 0 R → ∀ t ∈ Icc t₃ t₄,
        exp (-C * (2+P+dist y k)^C) ≤ energy (w t) (ball y 1) := by
  obtain ⟨c,hc,hc',h⟩ := transfer_cost tao
  let C := max 8 ((20000/c)^2)
  have hC : 8 ≤ C := le_max_left _ _
  have hC' : (20000/c)^2 ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  intro w k P s₁ s₂ R hp hlen hi
  have hp' : 0 < P := by linarith
  let T := c/P^2
  have ht : 0 < T := by unfold T; positivity
  have hwidth : P^(-C) ≤ s₂-T-(s₁+2*T) := by
    have h₁ : P^(-C) ≤ P^(-(2:ℝ)) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [rpow_neg hp'.le 2,rpow_two] at h₁
    have h₂ : (P^2)⁻¹ + 3*T ≤ P⁻¹ := by
      unfold T
      field_simp
      linarith
    linarith
  refine ⟨s₁+2*T,s₂-T,by linarith,by linarith,hwidth,?_⟩
  intro y hy s hs
  let D := 2+P+dist y k
  have hd : P ≤ D := by unfold D; linarith [dist_nonneg (x := y) (y := k)]
  obtain ⟨z,hz,he⟩ := construct_test ext hi hp ht hs y hy
  rw [← he]
  exact (polynomial_transfer hc hp hd hC hC').trans (h P D hp hd z hz)


theorem data_of_interval (law : VorticityEquation)
    {u : Velocity} {p : Pressure} {k : Site} {P start s₁ s₂ R : ℝ}
    (hs : Solution u p (ball 0 R) (Icc s₁ s₂)) (hi : localSource u k P start s₁ s₂ R) :
    Data (vorticity u) (point k) P s₁ s₂ R where
  sm := (law _ _ _ _ isOpen_ball hs).1
  lhs s h := (hi.2.2.2 s h).2
  size s h x hx := by
    have h' := Ioo_subset_Icc_self h
    have hsize := (hi.2.2.2 s h').1 x hx
    have hder := smooth_second isOpen_ball hs h' hx
    unfold vorticity
    unfold jet at hsize
    linarith [curl_norm (u s) x,curl_grad_norm hder,norm_nonneg (u s x),
      sqrt_nonneg (gradSq (u s) x),norm_nonneg (iteratedFDeriv ℝ 2 (u s) x)]
  op s h x hx := by
    have hsize := (hi.2.2.2 s (Ioo_subset_Icc_self h)).1 x hx
    have h1 : √(gradSq (u s) x) ≤ P := by
      unfold jet at hsize
      linarith [norm_nonneg (u s x),norm_nonneg (iteratedFDeriv ℝ 2 (u s) x)]
    have h2 : ‖u s x‖ ≤ P := by
      unfold jet at hsize
      linarith [sqrt_nonneg (gradSq (u s) x),norm_nonneg (iteratedFDeriv ℝ 2 (u s) x)]
    apply (vortex_operator law isOpen_ball hs (by rwa [interior_Icc]) hx).trans
    rw [mul_add,mul_comm (√(gradSq (vorticity u s) x))]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _))



end Inside
end CriticalFlow
