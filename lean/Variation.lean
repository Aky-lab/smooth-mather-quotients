import Summation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Barrier

variable {Z : Type*} [PseudoMetricSpace Z]

/-- Comparison through two intermediate points, valid for any p ≥ 0. -/
lemma triangle_power {p : ℝ} (hp : 0 ≤ p) (x y z w : Z) :
    dist x w ^ p ≤ 3^p * (dist x y ^ p + dist y z ^ p + dist z w ^ p) := by
  let a := dist x y
  let b := dist y z
  let c := dist z w
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hc : 0 ≤ c := dist_nonneg
  let d := max a (max b c)
  have h₁ : a ≤ d := le_max_left _ _
  have h₂ : b ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : c ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have h₄ : dist x w ≤ 3*d := by
    have hh : dist x w ≤ a+b+c := by
      exact (dist_triangle x z w).trans (add_le_add_left (dist_triangle x y z) _)
    linarith
  apply (Real.rpow_le_rpow dist_nonneg h₄ hp).trans
  rw [Real.mul_rpow (by norm_num) (ha.trans h₁)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpa : 0 ≤ a^p := Real.rpow_nonneg ha _
  have hpb : 0 ≤ b^p := Real.rpow_nonneg hb _
  have hpc : 0 ≤ c^p := Real.rpow_nonneg hc _
  change d^p ≤ a^p + b^p + c^p
  rcases max_choice a (max b c) with h | h
  · rw [show d = a from h]; linarith
  rw [show d = max b c from h]
  rcases max_choice b c with h' | h' <;> rw [h'] <;> linarith

def defect (p : ℝ) (z k : ℕ → Z) (j : ℕ) := dist (z j) (k j) ^ p

variable {T : Type*} [PseudoMetricSpace T] {C p D : ℝ} {a : ℕ → ℝ}
    {z k : ℕ → Z} {t : ℕ → T} {m : ℕ}

lemma variation_bound (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hstep : ∀ i < m, dist (z i) (z (i+1)) ^ p ≤ D * a i)
    (hflat : ∀ i < m, dist (t i) (t (i+1)) ≤ C * dist (k i) (k (i+1)) ^ p) :
    ∑ i ∈ range m, dist (t i) (t (i+1)) ≤
      C * 3^p * (2 * (∑ j ∈ range (m+1), defect p z k j) + D * total m a) := by
  let d := defect p z k
  have h (i : ℕ) (hi : i ∈ range m) :
      dist (t i) (t (i+1)) ≤ C * 3^p * (d i + D * a i + d (i+1)) := by
    have hi' := mem_range.mp hi
    apply (hflat i hi').trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply (triangle_power hp (k i) (z i) (z (i+1)) (k (i+1))).trans
    rw [dist_comm (k i)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add_left (add_le_add_right (hstep i hi') _) _
  have h0 (i : ℕ) : 0 ≤ d i := Real.rpow_nonneg dist_nonneg _
  have h₁ : ∑ i ∈ range m, d i ≤ ∑ j ∈ range (m+1), d j := by
    rw [sum_range_succ]; exact le_add_of_nonneg_right (h0 _)
  have h₂ : ∑ i ∈ range m, d (i+1) ≤ ∑ j ∈ range (m+1), d j := by
    rw [sum_range_succ']; exact le_add_of_nonneg_right (h0 _)
  apply (sum_le_sum h).trans
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold total
  change _ ≤ 2 * (∑ j ∈ range (m+1), d j) + _
  linarith

end Barrier
