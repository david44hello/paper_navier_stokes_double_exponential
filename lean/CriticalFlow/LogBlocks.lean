-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Persistence

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

lemma annulus_eq_ball_diff_closedBall (p : Space) (a b : ℝ) :
    annulus p a b = ball p b \ closedBall p a := by
  ext y
  simp only [annulus, Set.mem_ofPred_eq, Set.mem_sdiff, mem_ball, mem_closedBall, not_le, and_comm]

lemma isOpen_annulus (p : Space) (a b : ℝ) : IsOpen (annulus p a b) := by
  rw [annulus_eq_ball_diff_closedBall]
  exact isOpen_ball.sdiff isClosed_closedBall

lemma measurableSet_annulus (p : Space) (a b : ℝ) : MeasurableSet (annulus p a b) :=
  (isOpen_annulus p a b).measurableSet

lemma annulus_subset_ball (p : Space) (a b : ℝ) : annulus p a b ⊆ ball p b :=
  fun _ hy => hy.2

lemma disjoint_annulus_of_mul_le {p : Space} {K r r' : ℝ} (hrr' : 2 * K * r ≤ r') :
    Disjoint (annulus p (r / 2) (K * r)) (annulus p (r' / 2) (K * r')) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  have h1 : dist y p < K * r := hy1.2
  have h2 : r' / 2 < dist y p := hy2.1
  linarith

/-- The `m`-th logarithmic-scale block `(r₁ * q^{-(m+1)}, r₁ * q^{-m}]`. -/
def logBlock (r₁ q : ℝ) (m : ℕ) : Set ℝ :=
  Ioc (r₁ * (q⁻¹) ^ (m + 1)) (r₁ * (q⁻¹) ^ m)

lemma measurableSet_logBlock (r₁ q : ℝ) (m : ℕ) : MeasurableSet (logBlock r₁ q m) :=
  measurableSet_Ioc

lemma logBlock_endpt_anti {r₁ q : ℝ} (hr₁ : 0 ≤ r₁) (hq : 1 < q) {m n : ℕ} (hmn : m ≤ n) :
    r₁ * (q⁻¹) ^ n ≤ r₁ * (q⁻¹) ^ m := by
  have hq_inv_nonneg : 0 ≤ q⁻¹ := by positivity
  have hq_inv_le_one : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_inv_nonneg hq_inv_le_one hmn) hr₁

lemma pairwise_disjoint_logBlock {r₁ q : ℝ} (hr₁ : 0 ≤ r₁) (hq : 1 < q) :
    Pairwise (Disjoint on (logBlock r₁ q)) := by
  have hlt : ∀ {m n : ℕ}, m < n → Disjoint (logBlock r₁ q m) (logBlock r₁ q n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    have hle : r₁ * (q⁻¹) ^ n ≤ r₁ * (q⁻¹) ^ (m + 1) :=
      logBlock_endpt_anti hr₁ hq (Nat.succ_le_of_lt hmn)
    have h1 : r₁ * (q⁻¹) ^ (m + 1) < x := hxm.1
    have h2 : x ≤ r₁ * (q⁻¹) ^ n := hxn.2
    linarith
  intro m n hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h
  · exact (hlt h).symm

lemma biUnion_range_logBlock {r₁ q : ℝ} (hr₁ : 0 ≤ r₁) (hq : 1 < q) :
    ∀ M : ℕ, (⋃ m ∈ Finset.range M, logBlock r₁ q m) = Ioc (r₁ * (q⁻¹) ^ M) r₁
  | 0 => by simp
  | M + 1 => by
      rw [Finset.range_add_one, Finset.set_biUnion_insert, biUnion_range_logBlock hr₁ hq M]
      unfold logBlock
      have h1 : r₁ * (q⁻¹) ^ (M + 1) ≤ r₁ * (q⁻¹) ^ M :=
        logBlock_endpt_anti hr₁ hq (Nat.le_succ M)
      have h2 : r₁ * (q⁻¹) ^ M ≤ r₁ := by
        simpa using logBlock_endpt_anti hr₁ hq (Nat.zero_le M)
      exact Set.Ioc_union_Ioc_eq_Ioc h1 h2

/-- Upper bound for the logarithmic indicator integral over `(a, b]` with `0 < a ≤ b`. -/
lemma setIntegral_indicator_inv_Ioc_le {S : Set ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hint : IntegrableOn (S.indicator (fun s => s⁻¹)) (Ioc a b) volume) :
    ∫ r in Ioc a b, S.indicator (fun s => s⁻¹) r ≤ (b - a) * a⁻¹ := by
  have hconst_int : IntegrableOn (fun _ : ℝ => a⁻¹) (Ioc a b) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  calc
    ∫ r in Ioc a b, S.indicator (fun s => s⁻¹) r
      ≤ ∫ _ in Ioc a b, a⁻¹ := by
        refine setIntegral_mono_on hint hconst_int measurableSet_Ioc (fun r hr => ?_)
        by_cases hrs : r ∈ S
        · rw [Set.indicator_of_mem hrs]
          exact inv_anti₀ ha hr.1.le
        · rw [Set.indicator_of_notMem hrs]
          positivity
    _ = volume.real (Ioc a b) * a⁻¹ := by
        rw [setIntegral_const, smul_eq_mul]
    _ = (b - a) * a⁻¹ := by
        simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Upper bound `q` for the logarithmic indicator integral on a single `logBlock r₁ q m`. -/
lemma setIntegral_indicator_inv_logBlock_le {S : Set ℝ} {r₁ q : ℝ} {m : ℕ}
    (hr₁ : 0 < r₁) (hq : 1 < q)
    (hint : IntegrableOn (S.indicator (fun s => s⁻¹)) (logBlock r₁ q m) volume) :
    ∫ r in logBlock r₁ q m, S.indicator (fun s => s⁻¹) r ≤ q := by
  let a : ℝ := r₁ * (q⁻¹) ^ (m + 1)
  let b : ℝ := r₁ * (q⁻¹) ^ m
  have ha : 0 < a := by positivity
  have hab : a ≤ b := logBlock_endpt_anti hr₁.le hq (Nat.le_succ m)
  have hqa : b = q * a := by
    dsimp only [a, b]
    have hq_ne : q ≠ 0 := by positivity
    rw [pow_succ']
    field_simp
  have hle := setIntegral_indicator_inv_Ioc_le ha hab hint
  calc
    ∫ r in logBlock r₁ q m, S.indicator (fun s => s⁻¹) r
      ≤ (b - a) * a⁻¹ := hle
    _ = (q * a - a) * a⁻¹ := by rw [hqa]
    _ = q - 1 := by
        have ha_ne : a ≠ 0 := ne_of_gt ha
        field_simp
    _ ≤ q := by linarith

/-- Selection of multiplicatively `q`-separated good radii via integration over logarithmic
blocks and even/odd block parity splitting. -/
theorem exists_separated_radii
    {H : ℝ → ℝ} {r₀ r₁ L q c₀ : ℝ} (N : ℕ)
    (hr₁ : 0 < r₁) (hr₁₀ : r₁ ≤ r₀) (hq : 1 < q) (hc₀ : 0 < c₀) (hN : 1 ≤ N)
    (hdense : c₀ * Real.log (r₀ / (r₁ * (q⁻¹) ^ (2 * N))) ≤
      ∫ r in Icc (r₁ * (q⁻¹) ^ (2 * N)) r₀, {s | H s ≤ L}.indicator (fun s => s⁻¹) r) :
    ∃ S : Finset ℝ,
      (∀ r ∈ S, r₁ * (q⁻¹) ^ (2 * N) < r ∧ r ≤ r₁ ∧ H r ≤ L) ∧
      (∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → q * r ≤ r' ∨ q * r' ≤ r) ∧
      c₀ * Real.log (r₀ / (r₁ * (q⁻¹) ^ (2 * N))) - (r₀ - r₁) * r₁⁻¹ ≤
        2 * q * (S.card : ℝ) := by
  classical
  let ρ : ℝ := r₁ * (q⁻¹) ^ (2 * N)
  let indF : ℝ → ℝ := {s | H s ≤ L}.indicator (fun s => s⁻¹)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_r₁ : ρ < r₁ := by
    have hpow : (q⁻¹) ^ (2 * N) < 1 :=
      pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) (by omega)
    calc
      ρ = r₁ * (q⁻¹) ^ (2 * N) := rfl
      _ < r₁ * 1 := mul_lt_mul_of_pos_left hpow hr₁
      _ = r₁ := mul_one r₁
  have hρ_lt_r₀ : ρ < r₀ := hρ_lt_r₁.trans_le hr₁₀
  have hlog_pos : 0 < Real.log (r₀ / ρ) :=
    Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt_r₀)
  have hint_pos : 0 < ∫ r in Icc ρ r₀, indF r :=
    lt_of_lt_of_le (mul_pos hc₀ hlog_pos) hdense
  have hint_Icc : IntegrableOn indF (Icc ρ r₀) volume := by
    by_contra hnot
    have hzero : ∫ r in Icc ρ r₀, indF r = 0 := integral_undef hnot
    linarith
  have hint_Ioc_low : IntegrableOn indF (Ioc ρ r₁) volume :=
    hint_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr₁₀))
  have hint_Ioc_top : IntegrableOn indF (Ioc r₁ r₀) volume :=
    hint_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hρ_lt_r₁.le))
  have hsplit_top :
      ∫ r in Icc ρ r₀, indF r = (∫ r in Ioc ρ r₁, indF r) + ∫ r in Ioc r₁ r₀, indF r := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc]
    have hunion : Ioc ρ r₀ = Ioc ρ r₁ ∪ Ioc r₁ r₀ :=
      (Set.Ioc_union_Ioc_eq_Ioc hρ_lt_r₁.le hr₁₀).symm
    have hdisj : Disjoint (Ioc ρ r₁) (Ioc r₁ r₀) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge hx1.2 hx2.1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_Ioc_low hint_Ioc_top]
  have htop_le : ∫ r in Ioc r₁ r₀, indF r ≤ (r₀ - r₁) * r₁⁻¹ :=
    setIntegral_indicator_inv_Ioc_le hr₁ hr₁₀ hint_Ioc_top
  have hblock_sub : ∀ m ∈ Finset.range (2 * N), logBlock r₁ q m ⊆ Ioc ρ r₁ := by
    intro m hm
    rw [← biUnion_range_logBlock hr₁.le hq (2 * N)]
    exact Set.subset_biUnion_of_mem hm
  have hint_block : ∀ m ∈ Finset.range (2 * N), IntegrableOn indF (logBlock r₁ q m) volume :=
    fun m hm => hint_Ioc_low.mono_set (hblock_sub m hm)
  have hlow_sum :
      ∫ r in Ioc ρ r₁, indF r = ∑ m ∈ Finset.range (2 * N), ∫ r in logBlock r₁ q m, indF r := by
    rw [← biUnion_range_logBlock hr₁.le hq (2 * N)]
    exact integral_biUnion_finset (Finset.range (2 * N))
      (fun m _ => measurableSet_logBlock r₁ q m)
      ((pairwise_disjoint_logBlock hr₁.le hq).set_pairwise _)
      hint_block
  let P : ℕ → Prop := fun m => ∃ r ∈ logBlock r₁ q m, H r ≤ L
  let G : Finset ℕ := (Finset.range (2 * N)).filter P
  have hsum_G :
      (∑ m ∈ Finset.range (2 * N), ∫ r in logBlock r₁ q m, indF r) ≤ (G.card : ℝ) * q := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * N)) P]
    have hbad_zero :
        ∑ m ∈ (Finset.range (2 * N)).filter (fun m => ¬ P m),
          (∫ r in logBlock r₁ q m, indF r) = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      have hnotP : ¬ P m := (Finset.mem_filter.mp hm).2
      refine setIntegral_eq_zero_of_forall_eq_zero (fun r hr => ?_)
      have hr_not : r ∉ {s | H s ≤ L} := fun hrs => hnotP ⟨r, hr, hrs⟩
      exact Set.indicator_of_notMem hr_not _
    rw [hbad_zero, add_zero]
    calc
      ∑ m ∈ G, ∫ r in logBlock r₁ q m, indF r
        ≤ ∑ _m ∈ G, q := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hm_range : m ∈ Finset.range (2 * N) := (Finset.mem_filter.mp hm).1
          exact setIntegral_indicator_inv_logBlock_le hr₁ hq (hint_block m hm_range)
      _ = (G.card : ℝ) * q := by simp
  let G_even : Finset ℕ := G.filter (fun m => m % 2 = 0)
  let G_odd : Finset ℕ := G.filter (fun m => ¬ (m % 2 = 0))
  have hcard_split : G_even.card + G_odd.card = G.card := by
    simpa [G_even, G_odd] using
      Finset.sum_filter_add_sum_filter_not G (fun m => m % 2 = 0) (fun _ => (1 : ℕ))
  let M_set : Finset ℕ := if G_odd.card ≤ G_even.card then G_even else G_odd
  have hM_sub : M_set ⊆ G := by
    dsimp only [M_set]
    split_ifs <;> exact Finset.filter_subset _ G
  have hG_le_2M : G.card ≤ 2 * M_set.card := by
    dsimp only [M_set]
    split_ifs with h <;> omega
  have hM_parity : ∀ m₁ ∈ M_set, ∀ m₂ ∈ M_set, m₁ < m₂ → m₁ + 2 ≤ m₂ := by
    intro m₁ hm₁ m₂ hm₂ hlt
    dsimp only [M_set] at hm₁ hm₂
    split_ifs at hm₁ hm₂
    · have h1 : m₁ % 2 = 0 := (Finset.mem_filter.mp hm₁).2
      have h2 : m₂ % 2 = 0 := (Finset.mem_filter.mp hm₂).2
      omega
    · have h1 : ¬ (m₁ % 2 = 0) := (Finset.mem_filter.mp hm₁).2
      have h2 : ¬ (m₂ % 2 = 0) := (Finset.mem_filter.mp hm₂).2
      omega
  let rad : ℕ → ℝ := fun m => if h : P m then Classical.choose h else 0
  have hrad_spec : ∀ m ∈ M_set, rad m ∈ logBlock r₁ q m ∧ H (rad m) ≤ L := by
    intro m hm
    have hPm : P m := (Finset.mem_filter.mp (hM_sub hm)).2
    dsimp only [rad]
    simp only [hPm, ↓reduceDIte]
    exact Classical.choose_spec hPm
  have hrad_inj : Set.InjOn rad (↑M_set) := by
    intro m₁ hm₁ m₂ hm₂ heq
    by_contra hne
    have hdisj := pairwise_disjoint_logBlock hr₁.le hq hne
    have hr₁_in : rad m₁ ∈ logBlock r₁ q m₁ := (hrad_spec m₁ hm₁).1
    have hr₂_in : rad m₁ ∈ logBlock r₁ q m₂ := heq ▸ (hrad_spec m₂ hm₂).1
    exact Set.disjoint_left.mp hdisj hr₁_in hr₂_in
  let S : Finset ℝ := M_set.image rad
  have hS_card : S.card = M_set.card := Finset.card_image_of_injOn hrad_inj
  refine ⟨S, ?_, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
    have hspec := hrad_spec m hm
    have hm_range : m ∈ Finset.range (2 * N) := (Finset.mem_filter.mp (hM_sub hm)).1
    have h_in_Ioc : rad m ∈ Ioc ρ r₁ := hblock_sub m hm_range hspec.1
    exact ⟨h_in_Ioc.1, h_in_Ioc.2, hspec.2⟩
  · intro r hr r' hr' hne
    rcases Finset.mem_image.mp hr with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hr' with ⟨m₂, hm₂, rfl⟩
    have hm_ne : m₁ ≠ m₂ := fun h => hne (congrArg rad h)
    have hsep : ∀ {a b : ℕ}, a ∈ M_set → b ∈ M_set → a < b → q * rad b ≤ rad a := by
      intro a b ha hb hab
      have hab2 : a + 2 ≤ b := hM_parity a ha b hb hab
      have ha_in : r₁ * (q⁻¹) ^ (a + 1) < rad a := (hrad_spec a ha).1.1
      have hb_in : rad b ≤ r₁ * (q⁻¹) ^ b := (hrad_spec b hb).1.2
      have h_anti : r₁ * (q⁻¹) ^ b ≤ r₁ * (q⁻¹) ^ (a + 2) :=
        logBlock_endpt_anti hr₁.le hq hab2
      have hq_pos : 0 < q := by linarith
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      calc
        q * rad b ≤ q * (r₁ * (q⁻¹) ^ (a + 2)) :=
          mul_le_mul_of_nonneg_left (hb_in.trans h_anti) hq_pos.le
        _ = r₁ * (q⁻¹) ^ (a + 1) := by
          rw [show a + 2 = (a + 1) + 1 from rfl, pow_succ']
          field_simp
        _ ≤ rad a := ha_in.le
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · exact Or.inr (hsep hm₁ hm₂ hlt)
    · exact Or.inl (hsep hm₂ hm₁ hgt)
  · have hcard_real : (G.card : ℝ) * q ≤ 2 * q * (S.card : ℝ) := by
      rw [hS_card]
      have hnat : (G.card : ℝ) ≤ 2 * (M_set.card : ℝ) := by exact_mod_cast hG_le_2M
      have hq_nonneg : 0 ≤ q := by linarith
      nlinarith
    linarith


end CriticalFlow
