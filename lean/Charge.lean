import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Finite paths and costs over all relevant scales. -/
open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Barrier

def near (i j h : ℕ) : Prop := i ≤ j + h ∧ j ≤ i + h
instance (i j h : ℕ) : Decidable (near i j h) := by unfold near; infer_instance

/-- Cost of all edges within h positions of vertex j. -/
def localCost (m h : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range m, if near i j h then a i else 0

def total (m : ℕ) (a : ℕ → ℝ) : ℝ := ∑ i ∈ range m, a i

variable {m : ℕ} {a : ℕ → ℝ}

lemma local_nonneg (ha : ∀ i < m, 0 ≤ a i) (h j : ℕ) :
    0 ≤ localCost m h a j := by
  apply sum_nonneg
  intro i hi
  split
  · exact ha i (mem_range.mp hi)
  · exact le_rfl

lemma total_nonneg (ha : ∀ i < m, 0 ≤ a i) : 0 ≤ total m a :=
  sum_nonneg fun i hi => ha i (mem_range.mp hi)

lemma mem_bound (i h m : ℕ) :
    ((range (m+1)).filter (fun j => near i j h)).card ≤ 2*h+1 := by
  have hs : ((range (m+1)).filter (fun j => near i j h)) ⊆ Icc (i-h) (i+h) := by
    intro j hj
    have hh := (mem_filter.mp hj).2
    unfold near at hh
    exact mem_Icc.mpr ⟨by omega,hh.2⟩
  apply le_trans (card_le_card hs)
  rw [Nat.card_Icc]
  omega

/-- Every edge can be charged at most 2h+1 times, without any
    independence or non-overlap hypothesis. -/
lemma sum_local (ha : ∀ i < m, 0 ≤ a i) (h : ℕ) :
    ∑ j ∈ range (m+1), localCost m h a j ≤ (2*(h:ℝ)+1) * total m a := by
  unfold localCost total
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (ha i (mem_range.mp hi))
  exact_mod_cast mem_bound i h m

/-- The area under occupied scales has a bound for any finite
    set of scales. We keep the short-path error as an arbitrary
    number, independent of vertex. -/
lemma charge_finite {d slack : ℕ → ℝ} {M : Finset ℕ}
    (ha : ∀ i < m, 0 ≤ a i) (L : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hs : ∀ n, 0 ≤ slack n)
    (H : ∀ j ≤ m, ∃ n ∈ M, d j ≤ w n * localCost m (L n) a j + slack n) :
    ∑ j ∈ range (m+1), d j ≤
      (∑ n ∈ M, w n * (2*(L n:ℝ)+1)) * total m a +
        ((m:ℝ)+1) * (∑ n ∈ M, slack n) := by
  have hb : ∀ j, j ∈ range (m+1) →
      d j ≤ ∑ n ∈ M, (w n * localCost m (L n) a j + slack n) := by
    intro j hj
    obtain ⟨n,hn,h⟩ := H j (by simpa using mem_range.mp hj)
    exact h.trans (single_le_sum
      (f := fun k => w k * localCost m (L k) a j + slack k)
      (fun k _ => add_nonneg (mul_nonneg (hw k) (local_nonneg ha _ _)) (hs k)) hn)
  apply le_trans (sum_le_sum hb)
  rw [sum_comm, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range, Nat.cast_add,
      Nat.cast_one, mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sum_local ha _) (hw _)) _

end Barrier
