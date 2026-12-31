import Scales

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Barrier

variable {Z T : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace T]
    {F B C R E : ℝ} {a : ℕ → ℝ} {z k : ℕ → Z}
    {L : ℕ → ℕ} {m : ℕ}

/-- A sampled path which stays near K whenever a full block is cheap.
    k is a chosen nearest point on K for each sample. -/
structure Samples (K : Set Z) (R F E : ℝ) (L : ℕ → ℕ)
    (m : ℕ) (z k : ℕ → Z) (a : ℕ → ℝ) : Prop where
  positive : ∀ i < m, 0 ≤ a i
  step : ∀ i < m, dist (z i) (z (i+1)) ^ 2 ≤ F*a i
  bounded : ∀ i < m, dist (z i) (z (i+1)) ≤ R
  inK : ∀ i ≤ m, k i ∈ K
  nearest : ∀ i ≤ m, ∀ x ∈ K, dist (z i) (k i) ≤ dist (z i) x
  diameter : ∀ i ≤ m, dist (z i) (k i) ≤ R
  blocks : ∀ n s : ℕ, s + L n ≤ m → window s (L n) a ≤ E*actionRate^n →
    ∀ j, s ≤ j → j ≤ s+L n → ∃ x ∈ K, dist (z j) x ≤ R*radiusRate^n

def cap (R : ℝ) : ℝ := R^exponent/flatRate

lemma cap_bound (R : ℝ) (hR : 0 ≤ R) {x : ℝ}
    (hx : 0 ≤ x) (h : x ≤ R) : x^exponent ≤ cap R := by
  apply (Real.rpow_le_rpow hx h exponent_pos.le).trans
  apply (le_div_iff₀ flat_pos).mpr
  exact mul_le_of_le_one_right (Real.rpow_nonneg hR _) (flat_lt_action.trans action_lt_one).le

lemma cap_level (R : ℝ) (hR : 0 ≤ R) {x : ℝ} (n : ℕ)
    (hx : 0 ≤ x) (h : x ≤ R*radiusRate^n) :
    x^exponent ≤ cap R * flatRate^(n+1) := by
  apply (Real.rpow_le_rpow hx h exponent_pos.le).trans
  rw [Real.mul_rpow hR (pow_nonneg radius_pos.le _), ← Real.rpow_natCast_mul radius_pos.le,
      mul_comm (n:ℝ), Real.rpow_mul_natCast radius_pos.le, radius_power]
  unfold cap
  rw [pow_succ]
  have := flat_pos
  exact le_of_eq (by field_simp)

variable {K : Set Z} {τ : Z → T} {R' : ℝ}

lemma Samples.full (h : Samples K R F E L m z k a) (hR : 0 ≤ R')
    (hRR : R ≤ R') :
    BlockTest L (cap R') E flatRate actionRate m (defect exponent z k) a := by
  intro n s hs hc j h₁ h₂
  obtain ⟨x,hx,hd⟩ := h.blocks n s hs hc j h₁ h₂
  exact cap_level R' hR n dist_nonneg
    (((h.nearest j (h₂.trans hs) x hx).trans hd).trans
      (mul_le_mul_of_nonneg_right hRR (pow_nonneg radius_pos.le n)))

lemma Samples.short (h : Samples K R F E L m z k a) (hR : 0 ≤ R')
    (hF : 0 ≤ F) (hz : z 0 ∈ K)
    (hD : ∀ n, (L n:ℝ)*Real.sqrt (F*(E*actionRate^n)) ≤ R'*radiusRate^n) :
    ShortTest false L (cap R') E flatRate actionRate m (defect exponent z k) a := by
  intro _ n hn hc j hj
  apply cap_level R' hR n dist_nonneg
  apply (h.nearest j hj (z 0) hz).trans
  rw [dist_comm]
  exact (move hF h.positive h.step hc hn.le j hj).trans (hD n)

def mainCost (L : ℕ → ℕ) (R' C F E : ℝ) :=
  (1+2*C*3^exponent)*budget L (cap R') E flatRate actionRate +
    C*3^exponent*(R'^(exponent-2)*F)

/-- A positive, path-independent lower barrier. The conclusion works
    for arbitrary lengths, including paths shorter than every test. -/
theorem arc_barrier (K : Set Z) (τ : Z → T) (hC : 0 ≤ C)
    (hflat : ∀ x ∈ K, ∀ y ∈ K, dist (τ x) (τ y) ≤ C * dist x y ^ exponent)
    (hF : 0 ≤ F) (hR : 0 ≤ R) (hE : 0 < E)
    (hL : ∀ n : ℕ, (L n:ℝ) ≤ B*(1+(n:ℝ)^12)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (m : ℕ) (z k : ℕ → Z) (a : ℕ → ℝ),
      Samples K R F E L m z k a → z 0 ∈ K →
        dist (τ (k 0)) (τ (k m)) ≤ M * total m a := by
  obtain ⟨R',h₁,h₂⟩ := uniform_radius hF hE hL R
  have hr := hR.trans h₁
  refine ⟨max 1 (mainCost L R' C F E),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro m z k a h hz
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (total_nonneg h.positive))
  exact rooted exponent_pos.le hC
    (fun i hi => step_power dist_nonneg ((h.bounded i hi).trans h₁) (h.step i hi))
    (t := τ ∘ k) (fun i hi => hflat _ (h.inK i hi.le) _ (h.inK (i+1) hi))
    h.positive (fun j hj => cap_bound R' hr dist_nonneg ((h.diameter j hj).trans h₁))
    (div_nonneg (Real.rpow_nonneg hr _) flat_pos.le) hE flat_pos flat_lt_action
    action_lt_one.le (scale_summable hL) (h.full hr h₁) (h.short hr hF hz h₂)

#print axioms Barrier.arc_barrier
end Barrier
