import Summation

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Barrier

def window (s h : ℕ) (a : ℕ → ℝ) := ∑ i ∈ Ico s (s+h), a i

variable {m : ℕ} {a d : ℕ → ℝ} {s j h : ℕ}

lemma window_le (ha : ∀ i < m, 0 ≤ a i) (hs : s+h ≤ m)
    (hj : s ≤ j) (hj' : j ≤ s+h) : window s h a ≤ localCost m h a j := by
  unfold window localCost
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have hh := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold near; omega⟩
  intro i hi _
  exact ha i (mem_range.mp (mem_filter.mp hi).1)

lemma local_all (hm : m ≤ h) (hj : j ≤ m) : localCost m h a j = total m a := by
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact if_pos (by unfold near; omega)

variable {A E r e : ℝ} {L : ℕ → ℕ} {skip : Bool}

/-- A detector only has to report the defect inside an actual full window.
    The second condition can be discarded when a vanishing remainder is allowed. -/
def BlockTest (L : ℕ → ℕ) (A E r e : ℝ) (m : ℕ) (d a : ℕ → ℝ) : Prop :=
  ∀ n s : ℕ, s+L n ≤ m → window s (L n) a ≤ E*e^n →
    ∀ j, s ≤ j → j ≤ s+L n → d j ≤ A*r^(n+1)

def ShortTest (skip : Bool) (L : ℕ → ℕ) (A E r e : ℝ) (m : ℕ) (d a : ℕ → ℝ) : Prop :=
  skip = false → ∀ n : ℕ, m < L n → total m a ≤ E*e^n →
    ∀ j ≤ m, d j ≤ A*r^(n+1)

theorem detect_of_blocks (ha : ∀ i < m, 0 ≤ a i)
    (hB : BlockTest L A E r e m d a) (hS : ShortTest skip L A E r e m d a) :
    Detect skip L A E r e m d a := by
  intro j hj n h
  by_cases hh : L n ≤ m
  · right
    by_contra! h'
    let s := min j (m - L n)
    have h₁ : s + L n ≤ m := by unfold s; omega
    have h₂ : s ≤ j := min_le_left _ _
    have h₃ : j ≤ s + L n := by unfold s; omega
    exact (not_le_of_gt h) (hB n s h₁ ((window_le ha h₁ h₂ h₃).trans h'.le) j h₂ h₃)
  have hh' := lt_of_not_ge hh
  cases skip with
  | true => exact Or.inl ⟨rfl,hh'⟩
  | false =>
    right
    rw [local_all hh'.le hj]
    by_contra! h'
    exact (not_le_of_gt h) (hS rfl n hh' h'.le j hj)

end Barrier
