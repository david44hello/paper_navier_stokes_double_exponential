-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for Lean 4.37.1 from the lattice tiling proof by Dave Goel.

public import CriticalFlow.Defs

/-! # Cells of a cubic lattice, tiling, and a polynomial weight -/

@[expose] public section

namespace CriticalFlow.Lattice

open _root_.MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The cube `[0, L)ⁿ`. -/
def cell (n : ℕ) (L : ℝ) : Set (Space n) := {x | ∀ i, x i ∈ Ico 0 L}

@[simp] theorem lat_apply (L : ℝ) (k : Fin n → ℤ) (i : Fin n) : lat L k i = L * k i := rfl

theorem measurableSet_cell (L : ℝ) : MeasurableSet (cell n L) := by
  have h1 : cell n L = ⋂ i, (fun x : Space n => x i) ⁻¹' Ico 0 L := by
    ext x
    simp [cell]
  rw [h1]
  exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun x : Space n => x i)
    measurableSet_Ico

theorem norm_le_of_mem_cell {L : ℝ} {x : Space n} (hx : x ∈ cell n L) : ‖x‖ ≤ √n * |L| := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √(∑ _i : Fin n, |L| ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        have h1 := hx i
        gcongr
        rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
        exact h1.2.le.trans (le_abs_self L)
    _ = √n * |L| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (abs_nonneg L)]

theorem volume_cell_lt_top (L : ℝ) : volume (cell n L) < ⊤ := by
  refine (measure_mono (t := Metric.closedBall (0 : Space n) (√n * |L|)) fun x hx => ?_).trans_lt
    (isCompact_closedBall _ _).measure_lt_top
  simpa using norm_le_of_mem_cell hx

theorem volume_cell_pos {L : ℝ} (hL : 0 < L) : 0 < volume (cell n L) := by
  have hopen : IsOpen {x : Space n | ∀ i, x i ∈ Ioo 0 L} := by
    have h1 : {x : Space n | ∀ i, x i ∈ Ioo 0 L} = ⋂ i, (fun x : Space n => x i) ⁻¹' Ioo 0 L := by
      ext x
      simp
    rw [h1]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  refine (hopen.measure_pos volume ⟨WithLp.toLp 2 fun _ => L / 2, fun i => ?_⟩).trans_le
    (measure_mono fun x hx i => Ioo_subset_Ico_self (hx i))
  exact ⟨half_pos hL, half_lt_self hL⟩

theorem iUnion_cell {L : ℝ} (hL : 0 < L) :
    ⋃ k : Fin n → ℤ, (fun x => x - lat L k) ⁻¹' cell n L = univ := by
  rw [eq_univ_iff_forall]
  intro x
  refine mem_iUnion.2 ⟨fun i => ⌊x i / L⌋, fun i => ?_⟩
  have h2 := Int.floor_le (x i / L)
  have h3 := Int.lt_floor_add_one (x i / L)
  rw [le_div_iff₀ hL] at h2
  rw [div_lt_iff₀ hL] at h3
  simp only [PiLp.sub_apply, lat_apply, mem_Ico]
  constructor <;> linarith

theorem disjoint_cell {L : ℝ} (hL : 0 < L) : Pairwise (Function.onFun Disjoint
    fun k : Fin n → ℤ => (fun x => x - lat L k) ⁻¹' cell n L) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun x hx hy => hkl ?_
  ext i
  have h2 := hx i
  have h3 := hy i
  simp only [PiLp.sub_apply, lat_apply, mem_Ico] at h2 h3
  have h4 : L * ((k i : ℝ) - l i) < L * 1 := by linarith
  have h5 : L * ((l i : ℝ) - k i) < L * 1 := by linarith
  have h6 := lt_of_mul_lt_mul_left h4 hL.le
  have h7 := lt_of_mul_lt_mul_left h5 hL.le
  have h8 : k i - l i < 1 := by exact_mod_cast h6
  have h9 : l i - k i < 1 := by exact_mod_cast h7
  omega

/-- Space is tiled by the translates of the cube `[0, L)ⁿ` by the lattice `L ℤⁿ`. -/
theorem tsum_lintegral_cell {L : ℝ} (hL : 0 < L) (F : Space n → ℝ≥0∞) :
    ∑' k : Fin n → ℤ, ∫⁻ x in cell n L, F (x + lat L k) = ∫⁻ x, F x := by
  have h1 : ∀ k : Fin n → ℤ, ∫⁻ x in cell n L, F (x + lat L k) =
      ∫⁻ x in (fun x => x - lat L k) ⁻¹' cell n L, F x := by
    intro k
    rw [← (measurePreserving_add_right (volume : Measure (Space n))
      (lat L k)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) F, ← preimage_comp]
    congr 2
    ext x
    simp
  simp_rw [h1]
  have h2 : ∀ k : Fin n → ℤ, MeasurableSet ((fun x => x - lat L k) ⁻¹' cell n L) :=
    fun k => (measurable_id.sub_const _) (measurableSet_cell L)
  rw [← lintegral_iUnion h2 (disjoint_cell hL), iUnion_cell hL, Measure.restrict_univ]

/-! ### The weight -/

/-- The weight `(1 + |x|)^{-(n+1)}`. -/
noncomputable def wtr (x : Space n) : ℝ := ((1 + ‖x‖) ^ (n + 1))⁻¹

/-- The weight as an extended nonnegative number. -/
noncomputable def wt (x : Space n) : ℝ≥0∞ := ENNReal.ofReal (wtr x)

theorem wtr_pos (x : Space n) : 0 < wtr x := by
  unfold wtr
  positivity

/-- Moving the argument by a bounded vector changes the weight by a bounded factor. -/
theorem wtr_le_mul (x y : Space n) : wtr x ≤ (1 + ‖y‖) ^ (n + 1) * wtr (x + y) := by
  unfold wtr
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h1 := norm_add_le x y
  nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem lintegral_wt_lt_top : ∫⁻ x : Space n, wt x < ⊤ := by
  have h1 := finite_integral_one_add_norm (E := Space n) (μ := volume) (r := (n : ℝ) + 1)
    (by simp)
  refine (lintegral_congr fun x => ?_).trans_lt h1
  have h2 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  simp only [wt, wtr]
  rw [Real.rpow_neg h2.le]
  norm_cast

/-- Lattice sums of the weight are bounded. -/
theorem exists_tsum_wt_le {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ≥0, ∀ x : Space n, ∑' k : Fin n → ℤ, wt (x + lat L k) ≤ C := by
  set r : ℝ := √n * |L| with hr
  set c : ℝ≥0∞ := ENNReal.ofReal ((1 + r) ^ (n + 1)) with hc
  have hv0 := (volume_cell_pos (n := n) hL).ne'
  have hvt := (volume_cell_lt_top (n := n) L).ne
  have hfin : c * (∫⁻ x : Space n, wt x) / volume (cell n L) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top lintegral_wt_lt_top.ne) hv0
  refine ⟨(c * (∫⁻ x : Space n, wt x) / volume (cell n L)).toNNReal, fun x => ?_⟩
  rw [ENNReal.coe_toNNReal hfin, ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hvt),
    ← ENNReal.tsum_mul_right]
  calc ∑' k : Fin n → ℤ, wt (x + lat L k) * volume (cell n L)
      = ∑' k : Fin n → ℤ, ∫⁻ _ in cell n L, wt (x + lat L k) := by simp
    _ ≤ ∑' k : Fin n → ℤ, ∫⁻ s in cell n L, c * wt (x + (s + lat L k)) := by
        refine tsum_le_tsum fun k =>
          setLIntegral_mono' (measurableSet_cell L) fun s hs => ?_
        rw [hc, wt, wt, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((wtr_le_mul _ s).trans ?_)
        rw [show x + lat L k + s = x + (s + lat L k) by abel]
        have := norm_le_of_mem_cell hs
        have := (wtr_pos (x + (s + lat L k))).le
        gcongr
    _ = ∫⁻ s, c * wt (x + s) := tsum_lintegral_cell hL fun s => c * wt (x + s)
    _ = c * ∫⁻ x : Space n, wt x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left_eq_self]

end CriticalFlow.Lattice
