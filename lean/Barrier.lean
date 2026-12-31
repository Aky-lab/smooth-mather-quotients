import Variation
import Windows

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Barrier

variable {Z T : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace T]
    {C D p A E r e : ℝ} {a : ℕ → ℝ} {z k : ℕ → Z}
    {t : ℕ → T} {L : ℕ → ℕ} {m : ℕ} {skip : Bool}

def variation (m : ℕ) (t : ℕ → T) := ∑ i ∈ range m, dist (t i) (t (i+1))

/-- The summation theorem, with the endpoint-free version and a choice of
    whether to charge a tail. Both the domain and the range are arbitrary
    pseudometric spaces. -/
theorem obstruction (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hstep : ∀ i < m, dist (z i) (z (i+1)) ^ p ≤ D*a i)
    (hflat : ∀ i < m, dist (t i) (t (i+1)) ≤ C * dist (k i) (k (i+1)) ^ p)
    (ha : ∀ i < m, 0 ≤ a i) (hd : ∀ j ≤ m, defect p z k j ≤ A)
    (hA : 0 ≤ A) (hE : 0 < E) (hr : 0 < r) (hre : r < e)
    (he1 : e ≤ 1) (hc : Summable fun n : ℕ => (r/e)^n * (2*(L n:ℝ)+1))
    (hB : BlockTest L A E r e m (defect p z k) a)
    (hS : ShortTest skip L A E r e m (defect p z k) a) :
    (∑ j ∈ range (m+1), defect p z k j) + variation m t ≤
      ((1+2*C*3^p)*budget L A E r e + C*3^p*D)*total m a +
        (1+2*C*3^p)*remainder skip L A r m := by
  have hh := charge ha hd hA hE hr (hre.trans_le he1) (hr.trans hre) he1 hc
      (detect_of_blocks ha hB hS)
  have hv := variation_bound hp hC hstep hflat
  unfold variation
  have h0 : 0 ≤ 1+2*C*(3:ℝ)^p := by positivity
  linarith only [hv, mul_le_mul_of_nonneg_left hh h0]

/-- Every path with the anchored short-window property pays for
    its endpoint displacement independently of the number of steps. -/
theorem rooted (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hstep : ∀ i < m, dist (z i) (z (i+1)) ^ p ≤ D*a i)
    (hflat : ∀ i < m, dist (t i) (t (i+1)) ≤ C * dist (k i) (k (i+1)) ^ p)
    (ha : ∀ i < m, 0 ≤ a i) (hd : ∀ j ≤ m, defect p z k j ≤ A)
    (hA : 0 ≤ A) (hE : 0 < E) (hr : 0 < r) (hre : r < e)
    (he1 : e ≤ 1) (hc : Summable fun n : ℕ => (r/e)^n * (2*(L n:ℝ)+1))
    (hB : BlockTest L A E r e m (defect p z k) a)
    (hS : ShortTest false L A E r e m (defect p z k) a) :
    dist (t 0) (t m) ≤ ((1+2*C*3^p)*budget L A E r e + C*3^p*D)*total m a := by
  have hh := obstruction hp hC hstep hflat ha hd hA hE hr hre he1 hc hB hS
  rw [remainder_zero, mul_zero,add_zero] at hh
  have h₁ : 0 ≤ ∑ j ∈ range (m+1), defect p z k j :=
    sum_nonneg fun _ _ => Real.rpow_nonneg dist_nonneg _
  exact (dist_le_range_sum_dist t m).trans ((le_add_of_nonneg_left h₁).trans hh)

#print axioms Barrier.obstruction
#print axioms Barrier.rooted
end Barrier
