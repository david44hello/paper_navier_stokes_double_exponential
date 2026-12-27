-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch
public import CriticalFlow.Shell

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- The pressure kernel on lattice sites. -/
def siteKernel (k j : Site) : ℝ := ((1 + dist (point k) (point j)) ^ 4)⁻¹

theorem kernel_pos (k j : Site) : 0 < siteKernel k j := by unfold siteKernel; positivity

theorem kernel_symm (k j : Site) : siteKernel k j = siteKernel j k := by
  unfold siteKernel
  rw [dist_comm]

theorem kernel_bound :
    ∃ W : ℝ, 0 < W ∧ ∀ k : Site, ∀ F : Finset Site, ∑ j ∈ F, siteKernel k j ≤ W := by
  obtain ⟨W,hw⟩ := Lattice.exists_tsum_wt_le (n := 3) (L := 1) one_pos
  refine ⟨W + 1,by positivity,?_⟩
  intro k F
  have h (j : Site) : ENNReal.ofReal (siteKernel k j) = Lattice.wt (-point k + Lattice.lat 1 j) := by
    rw [kernel_symm,siteKernel,dist_eq_norm,neg_add_eq_sub]
    rfl
  have hs : ENNReal.ofReal (∑ j ∈ F, siteKernel k j) ≤ (W : ℝ≥0∞) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => (kernel_pos k j).le)]
    simp_rw [h]
    exact (sum_le_tsum _).trans (hw _)
  have ht := ENNReal.toReal_mono ENNReal.coe_ne_top hs
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => (kernel_pos _ _).le),
      ENNReal.coe_toReal] at ht
  linarith

/-- Jensen's inequality without normalizing the weights in the statement. -/
theorem weighted_power {ι : Type} (F : Finset ι) (w g : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hg : ∀ i, 0 ≤ g i) {W p : ℝ} (hp : 1 ≤ p) (hW : ∑ i ∈ F, w i ≤ W) :
    (∑ i ∈ F, w i * g i)^p ≤ W^(p-1) * ∑ i ∈ F, w i * (g i)^p := by
  have hp' : 0 < p := by linarith
  rcases F.eq_empty_or_nonempty with hF|hF
  · simp [hF,zero_rpow hp'.ne']
  let m := ∑ i ∈ F, w i
  have hm : 0 < m := Finset.sum_pos (fun i _ => hw i) hF
  have hn : ∑ i ∈ F, w i / m = 1 := by rw [← Finset.sum_div]; exact div_self hm.ne'
  have h := rpow_arith_mean_le_arith_mean_rpow F (fun i => w i / m) g
    (fun i _ => div_nonneg (hw i).le hm.le) hn (fun i _ => hg i) hp
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div] at h
  have hg' : 0 ≤ ∑ i ∈ F, w i * g i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hg i)
  rw [div_rpow hg' hm.le, div_le_iff₀ (rpow_pos_of_pos hm _)] at h
  have ht : 0 ≤ ∑ i ∈ F, w i * (g i)^p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (rpow_nonneg (hg i) _)
  calc
    _ ≤ _ := h
    _ = m^(p-1) * ∑ i ∈ F, w i * (g i)^p := by rw [rpow_sub hm, rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow hm.le hW (by linarith)) ht

def pressureSum (g : Site → ℝ) (k : Site) : ℝ := ∑' j, siteKernel k j * g j

/-- Discrete Young bound for the summable kernel and nonnegative input.
The budget is stated for arbitrary finite subsets, so every passage to
infinite sums is justified by a uniform bound. -/
theorem pressure_budget {g : Site → ℝ} {H W p : ℝ} (hg : ∀ i, 0 ≤ g i)
    (hB : ∀ F : Finset Site, ∑ j ∈ F, (g j)^p ≤ H)
    (hW : ∀ k : Site, ∀ F : Finset Site, ∑ j ∈ F, siteKernel k j ≤ W)
    (hw : 0 < W) (hp : 1 ≤ p) (F : Finset Site) :
    ∑ k ∈ F, (pressureSum g k)^p ≤ W^(p-1) * (W*H) := by
  have hc (k : Site) : Summable (fun j => siteKernel k j * g j) := by
    have hH : 0 ≤ H := by simpa using hB ∅
    have hh (j : Site) : g j ≤ H+1 := by
      have h₁ : (g j)^p ≤ H := by simpa using hB {j}
      rcases le_total (g j) 1 with h|h
      · linarith
      have h₂ := rpow_le_rpow_of_exponent_le h hp
      rw [rpow_one] at h₂
      linarith
    apply summable_of_sum_le (c := W*(H+1)) (fun j => mul_nonneg (kernel_pos _ _).le (hg _))
    intro G
    calc
      _ ≤ ∑ j ∈ G, siteKernel k j * (H+1) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hh j) (kernel_pos _ _).le
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hW _ _) (by positivity)
  have hl (k : Site) : Tendsto (fun G : Finset Site => (∑ j ∈ G, siteKernel k j * g j)^p)
      atTop (𝓝 ((pressureSum g k)^p)) :=
    by
      have hk : Tendsto (fun G : Finset Site => ∑ j ∈ G, siteKernel k j * g j)
          atTop (𝓝 (pressureSum g k)) := (hc k).hasSum
      exact hk.rpow_const (Or.inr (by linarith))
  apply le_of_tendsto' (tendsto_finsetSum F (fun k _ => hl k))
  intro G
  calc
    _ ≤ ∑ k ∈ F, W^(p-1) * ∑ j ∈ G, siteKernel k j * (g j)^p :=
      Finset.sum_le_sum fun k _ => weighted_power G _ g (kernel_pos k) hg hp (hW k G)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hw.le _)
      calc
        _ ≤ ∑ j ∈ G, W * (g j)^p := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (hg j) _)
          simpa only [fun k => kernel_symm j k] using hW j F
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hB G) hw.le

end CriticalFlow
