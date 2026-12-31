import Charge
import Mathlib.Analysis.Normed.Group.Tannery

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Barrier

/-- At each positive height up to A, choose the first scale for which the
    threshold is strictly smaller. Equality and the zero case are tracked. -/
lemma pick {x A r : ℝ} (hx : 0 < x) (hA : x ≤ A) (hr : 0 < r) (hr1 : r < 1) :
    ∃ n : ℕ, A*r^(n+1) < x ∧ x ≤ A*r^n := by
  have ht : Tendsto (fun n : ℕ => A * r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul A
  have h : ∃ n : ℕ, A*r^n < x := (ht.eventually (gt_mem_nhds hx)).exists
  have hp := Nat.find_spec h
  have hn : Nat.find h ≠ 0 := by
    intro he
    rw [he,pow_zero,mul_one] at hp
    exact (not_lt.mpr hA) hp
  have hm := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  exact ⟨Nat.find h - 1, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)],
          le_of_not_gt hm⟩

def fee (A E r e : ℝ) (n : ℕ) := (A/E)*(r/e)^n

def shortFee (skip : Bool) (L : ℕ → ℕ) (A r : ℝ) (m n : ℕ) :=
  if skip ∧ m < L n then A*r^n else 0

def budget (L : ℕ → ℕ) (A E r e : ℝ) :=
  ∑' n, fee A E r e n * (2*(L n:ℝ)+1)

def remainder (skip : Bool) (L : ℕ → ℕ) (A r : ℝ) (m : ℕ) :=
  ∑' n, ((m:ℝ)+1)*shortFee skip L A r m n

variable {A E r e : ℝ} {a d : ℕ → ℝ} {m : ℕ} {L : ℕ → ℕ}

lemma polynomial_summability {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    {k : ℕ} {B : ℝ}
    (hL : ∀ n : ℕ, (L n:ℝ) ≤ B*(1+(n:ℝ)^k)) :
    Summable fun n : ℕ => s^n * (2*(L n:ℝ)+1) := by
  have h₁ := summable_geometric_of_lt_one hs hs1
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one k
    (by simpa [Real.norm_eq_abs,abs_of_nonneg hs] using hs1 : ‖s‖ < 1)
  apply Summable.of_nonneg_of_le _ _ ((h₁.mul_left (2*B+1)).add (h₂.mul_left (2*B)))
  · intro n
    positivity
  intro n
  dsimp
  nlinarith [mul_le_mul_of_nonneg_left (hL n) (pow_nonneg hs n)]

lemma short_nonneg (hA : 0 ≤ A) (hr : 0 ≤ r) (s : Bool) (n : ℕ) :
    0 ≤ shortFee s L A r m n := by
  unfold shortFee
  split <;> positivity

lemma fee_sum (hc : Summable fun n : ℕ => (r/e)^n * (2*(L n:ℝ)+1)) (A E : ℝ) :
    Summable fun n => fee A E r e n * (2*(L n:ℝ)+1) := by
  simpa [fee,mul_assoc] using hc.mul_left (A/E)

lemma dominated_short (hA : 0 ≤ A) (hr : 0 ≤ r) (he : 0 < e) (he1 : e ≤ 1)
    (s : Bool) (m n : ℕ) :
    ((m:ℝ)+1)*shortFee s L A r m n ≤ A*((r/e)^n * (2*(L n:ℝ)+1)) := by
  unfold shortFee
  split
  next hh =>
    have h₁ : (m:ℝ)+1 ≤ 2*(L n:ℝ)+1 := by
      have h' : (m:ℝ) < (L n:ℝ) := by exact_mod_cast hh.2
      linarith
    have h₂ : r ≤ r/e := by
      rw [le_div_iff₀ he]
      exact mul_le_of_le_one_right hr he1
    rw [show ((m:ℝ)+1)*(A*r^n) = A*(r^n*((m:ℝ)+1)) by ring]
    gcongr
  next => rw [mul_zero]; positivity

lemma remainder_zero (L : ℕ → ℕ) (A r : ℝ) (m : ℕ) :
    remainder false L A r m = 0 := by
  simp [remainder,shortFee]

lemma remainder_tendsto (hA : 0 ≤ A) (hr : 0 ≤ r) (he : 0 < e) (he1 : e ≤ 1)
    (hc : Summable fun n : ℕ => (r/e)^n * (2*(L n:ℝ)+1)) (s : Bool) :
    Tendsto (remainder s L A r) atTop (𝓝 0) := by
  have hlim : ∀ n : ℕ, Tendsto (fun m : ℕ => ((m:ℝ)+1)*shortFee s L A r m n)
      atTop (𝓝 0) := by
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (L n)] with m hm
    simp [shortFee,not_lt.mpr hm]
  have hdom : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ‖((m:ℝ)+1)*shortFee s L A r m n‖ ≤
      A*((r/e)^n * (2*(L n:ℝ)+1)) := by
    apply Eventually.of_forall
    intro m n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (short_nonneg hA hr _ _))]
    exact dominated_short hA hr he he1 _ _ _
  simpa [remainder] using (tendsto_tsum_of_dominated_convergence
    (f := fun (m n : ℕ) => ((m:ℝ)+1)*shortFee s L A r m n)
    (g := fun _ => 0) (hc.mul_left A) hlim hdom)
end Barrier
