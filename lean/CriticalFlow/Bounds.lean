-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Growth
public import CriticalFlow.Claims

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

theorem Solution.restrict {u : Velocity} {p : Pressure} {Ω Ω' : Set Space} {I J : Set ℝ}
    (hs : Solution u p Ω I) (hΩ : Ω' ⊆ Ω) (hI : J ⊆ I) : Solution u p Ω' J where
  velocity := hs.velocity.mono (prod_mono hI hΩ)
  pressure := hs.pressure.mono (prod_mono hI hΩ)
  solenoidal := fun t ht x hx => hs.solenoidal t (hI ht) x (hΩ hx)
  momentum := fun t ht x hx => hs.momentum t (interior_mono hI ht) x (hΩ hx)

theorem critical.restrict {u : Velocity} {A : ℝ} {Ω Ω' : Set Space} {I J : Set ℝ}
    (hs : critical u Ω I A) (hΩ : Ω' ⊆ Ω) (hI : J ⊆ I) : critical u Ω' J A := by
  intro t ht
  obtain ⟨hi, h⟩ := hs t (hI ht)
  refine ⟨hi.mono_set hΩ, le_trans ?_ h⟩
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun _ => @hΩ _)

theorem one_le_doubleExp (C A : ℝ) : 1 ≤ doubleExp C A := one_le_exp_iff.mpr (exp_pos _).le

/-- A fixed power and a fixed multiplicative constant do not add an exponential. -/
theorem enlarge_doubleExp (C M : ℝ) (hC : 0 < C) (hM : 0 < M) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ A : ℝ, 2 ≤ A → M * (8 * doubleExp C A)^n ≤ doubleExp D A := by
  let d := M + 9*(n : ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d+C, by positivity, ?_⟩
  intro A hA
  have ha : 1 ≤ A := by linarith
  have ha' : 0 < A := by linarith
  let y := C * A^C
  let L := exp y
  have hL : 1 ≤ L := one_le_exp_iff.mpr (by unfold y; positivity)
  have hL' : 0 < L := exp_pos _
  have h1 : M ≤ exp (M*L) := by nlinarith [add_one_le_exp (M*L)]
  have h2 : 8 * doubleExp C A ≤ exp (9*L) := by
    change 8 * exp L ≤ _
    rw [show 9*L = 8*L + L by ring, exp_add]
    gcongr
    linarith [add_one_le_exp (8*L)]
  have hC' : C ≤ d+C := by linarith
  have hy : d + y ≤ (d+C) * A^(d+C) := by
    unfold y
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hd.le (one_le_rpow ha (by positivity)))
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha hC') hC.le)
  calc
    _ ≤ exp (M*L) * exp (9*L)^n := by gcongr <;> unfold doubleExp <;> positivity
    _ = exp (d*L) := by rw [← exp_natCast_mul, ← exp_add]; congr 1; unfold d; ring
    _ ≤ exp (exp d * L) := by
      gcongr
      linarith [add_one_le_exp d]
    _ = exp (exp (d+y)) := by rw [exp_add d y]
    _ ≤ _ := exp_le_exp.mpr (exp_le_exp.mpr hy)

/-- The open-neighborhood version of the interior velocity theorem controls the
last half of a global time interval. Approach a closed top from below. -/
theorem late_speed {u : Velocity} {p : Pressure} {T t A B : ℝ}
    (hsol : Solution u p univ (Icc 0 T)) (hcrit : critical u univ (Icc 0 T) A)
    (ht : 0 < t) (htT : t ≤ T)
    (hloc : ∀ (r : ℝ), 0 < r → ∀ (x : Space) (s : ℝ), localFlow u p x s r →
      critical u (ball x (4*r)) (Icc (s-4*r^2) s) A → r * ‖u s x‖ ≤ B) :
    ∀ s ∈ Icc (t/2) t, ∀ x : Space, Real.sqrt t * ‖u s x‖ ≤ 4*B := by
  intro s hs x
  have hs0 : 0 < s := by linarith [hs.1]
  have hsT := hs.2.trans htT
  have hlim : Tendsto (fun a => (a,x)) (𝓝[<] s) (𝓝[Icc 0 T ×ˢ (univ : Set Space)] (s,x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_ |>.prodMk_nhds
      tendsto_const_nhds, ?_⟩
    · exact tendsto_id
    · filter_upwards [Ioo_mem_nhdsLT hs0] with a ha
      exact ⟨⟨ha.1.le, ha.2.le.trans hsT⟩, trivial⟩
  have hu : Tendsto (fun a => u a x) (𝓝[<] s) (𝓝 (u s x)) :=
    (hsol.velocity.continuousOn (x := (s,x)) ⟨⟨hs0.le,hsT⟩,trivial⟩).tendsto.comp hlim
  apply le_of_tendsto (hu.norm.const_mul (Real.sqrt t))
  filter_upwards [Ioo_mem_nhdsLT (show t/4 < s by linarith [hs.1])] with a ha
  let r := Real.sqrt t / 4
  have hr : 0 < r := by unfold r; positivity
  have hI : Icc (a-4*r^2) a ⊆ Ioo 0 T := by
    intro z hz
    constructor
    · unfold r at hz
      nlinarith [hz.1, ha.1, Real.sq_sqrt ht.le]
    · exact hz.2.trans_lt (ha.2.trans_le hsT)
  have hl : localFlow u p x a r := ⟨univ,Ioo 0 T,isOpen_univ,isOpen_Ioo,
    subset_univ _, hI, hsol.restrict Subset.rfl Ioo_subset_Icc_self⟩
  have hh := hloc r hr x a hl (hcrit.restrict (subset_univ _) (hI.trans Ioo_subset_Icc_self))
  unfold r at hh
  linarith

def LateBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T A : ℝ, 0 < T → 2 ≤ A →
    ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Icc 0 T) →
    critical u univ (Icc 0 T) A →
    ∀ t ∈ Ioc 0 T, ∀ s ∈ Icc (t/2) t, ∀ x : Space,
      Real.sqrt t * ‖u s x‖ ≤ 4*doubleExp C A

/-- A dimensionless speed bound and the interior derivative estimate control
all spatial derivatives with constants depending only on their order. -/
theorem global_of_late (hl : LateBound) (hd : InteriorEstimate) : GlobalBound := by
  obtain ⟨C,hC,hglobal⟩ := hl
  intro j
  obtain ⟨M,hM,hm⟩ := hd 1 one_pos j
  obtain ⟨D,hD,hbig⟩ := enlarge_doubleExp C M hC hM (j+1)
  refine ⟨D,hD,?_⟩
  intro T A hT hA u p hu hc t ht x
  have ht' : 0 < t := ht.1
  let B := doubleExp C A
  have hb : 1 ≤ B := one_le_doubleExp C A
  have hb' : 0 < B := by linarith
  let R := Real.sqrt t / (8*B)
  have hr : 0 < R := by unfold R; positivity
  have hR : R ≤ Real.sqrt t / 2 := by
    unfold R
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) (by linarith)
  have hR' : t/2 ≤ t-R^2 := by nlinarith [Real.sq_sqrt ht'.le]
  have hsub : Ioc (t-R^2) t ⊆ Icc 0 T := fun _ hs =>
    ⟨(show 0 ≤ t-R^2 by linarith).trans hs.1.le, hs.2.trans ht.2⟩
  have hs := hglobal T A hT hA u p hu hc t ht
  have hu' : ∀ s ∈ Ioc (t-R^2) t, ∀ y ∈ ball x R, ‖u s y‖ ≤ 1/R := by
    intro s h y _
    have sp := hs s ⟨hR'.trans h.1.le,h.2⟩ y
    rw [show 1/R = 8*B/Real.sqrt t by unfold R; field_simp, le_div_iff₀ (by positivity)]
    nlinarith
  have hder := hm x t R hr u p (hu.toSolution.restrict (subset_univ _) hsub)
    hu' t ⟨sub_lt_self _ (by positivity),le_rfl⟩ x (mem_ball_self (by positivity))
  have hp : t ^ (((1 : ℝ) + j)/2) = Real.sqrt t ^ (j+1) := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast ht'.le]
    congr 1
    push_cast
    ring
  rw [hp]
  calc
    _ ≤ Real.sqrt t ^ (j+1) * (M / R^(j+1)) := by gcongr
    _ = M * (8 * B)^(j+1) := by
      unfold R
      rw [div_pow]
      field_simp
    _ ≤ doubleExp D A := hbig A hA

/-- The local theorem gives the global speed estimate without needing
a smooth extension on the far side of the terminal slice. -/
theorem global_of_local (hl : LocalBound) (hd : InteriorEstimate) : GlobalBound := by
  obtain ⟨C,hC,hlocal⟩ := hl
  apply global_of_late _ hd
  refine ⟨C,hC,?_⟩
  intro T A _ hA u p hu hc t ht
  exact late_speed hu.toSolution hc ht.1 ht.2 (by
    intro r hr' y s hsol hcrit
    exact hlocal r A hr' hA u p y s hsol hcrit s
      ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩ y (mem_ball_self hr'))

end CriticalFlow
