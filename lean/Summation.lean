import Decay

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Barrier

variable {A E r e : ℝ} {a d : ℕ → ℝ} {m : ℕ} {L : ℕ → ℕ} {skip : Bool}

/-- The hypothesis made on a finite path. The shift n+1 on r means
    that the threshold at level n+1 is charged at the price indexed by n.
    Re-indexing both sequences only changes A and E. -/
def Detect (skip : Bool) (L : ℕ → ℕ) (A E r e : ℝ)
    (m : ℕ) (d a : ℕ → ℝ) : Prop :=
  ∀ j ≤ m, ∀ n : ℕ, A*r^(n+1) < d j →
    (skip ∧ m < L n) ∨ E*e^n ≤ localCost m (L n) a j

lemma price_witness (ha : ∀ i < m, 0 ≤ a i) (hd : ∀ j ≤ m, d j ≤ A)
    (hA : 0 ≤ A) (hE : 0 < E) (hr : 0 < r) (hr1 : r < 1)
    (he : 0 < e) (htest : Detect skip L A E r e m d a) :
    ∀ j ≤ m, ∃ n : ℕ, d j ≤ fee A E r e n * localCost m (L n) a j +
       shortFee skip L A r m n := by
  intro j hj
  have hw (n : ℕ) : 0 ≤ fee A E r e n * localCost m (L n) a j := by
    exact mul_nonneg (by unfold fee; positivity) (local_nonneg ha _ _)
  by_cases h : 0 < d j
  · obtain ⟨n,hlo,hhi⟩ := pick h (hd j hj) hr hr1
    refine ⟨n, ?_⟩
    rcases htest j hj n hlo with hshort | hpay
    · simpa only [shortFee,if_pos hshort] using hhi.trans (le_add_of_nonneg_left (hw n))
    · apply le_add_of_le_of_nonneg _ (short_nonneg hA hr.le _ _)
      calc
        d j ≤ A*r^n := hhi
        _ = fee A E r e n * (E*e^n) := by
          unfold fee
          rw [div_pow]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hpay (by unfold fee; positivity)
  exact ⟨0,(le_of_not_gt h).trans (add_nonneg (hw _) (short_nonneg hA hr.le _ _))⟩

theorem charge (ha : ∀ i < m, 0 ≤ a i) (hd : ∀ j ≤ m, d j ≤ A)
    (hA : 0 ≤ A) (hE : 0 < E) (hr : 0 < r) (hr1 : r < 1)
    (he : 0 < e) (he1 : e ≤ 1)
    (hc : Summable fun n : ℕ => (r/e)^n * (2*(L n:ℝ)+1))
    (htest : Detect skip L A E r e m d a) :
    ∑ j ∈ range (m+1), d j ≤
      budget L A E r e * total m a + remainder skip L A r m := by
  have ht := price_witness ha hd hA hE hr hr1 he htest
  let f (j : ℕ) : ℕ := if hj : j ≤ m then (ht j hj).choose else 0
  let M := (range (m+1)).image f
  have hh : ∀ j ≤ m, ∃ n ∈ M, d j ≤ fee A E r e n * localCost m (L n) a j +
       shortFee skip L A r m n := by
    intro j hj
    refine ⟨f j,mem_image_of_mem f (mem_range.mpr (by omega)),?_⟩
    simp only [f,dif_pos hj]
    exact (ht j hj).choose_spec
  apply le_trans (charge_finite ha L (fee A E r e) (fun n => by unfold fee; positivity)
    (short_nonneg hA hr.le skip) hh)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (total_nonneg ha)
    exact (fee_sum hc A E).sum_le_tsum M fun n _ => by unfold fee; positivity
  · have hs : Summable fun n => ((m:ℝ)+1)*shortFee skip L A r m n :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (by positivity) (short_nonneg hA hr.le _ _))
        (dominated_short hA hr.le he he1 skip m) (hc.mul_left A)
    rw [mul_sum]
    exact hs.sum_le_tsum M fun n _ => mul_nonneg (by positivity) (short_nonneg hA hr.le _ _)
end Barrier
