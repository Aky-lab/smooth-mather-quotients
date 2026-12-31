import ArcBarrier

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Barrier

variable {Z T : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace T]
    {F B C R E : ℝ} {a : ℕ → ℝ} {z k : ℕ → Z}
    {L : ℕ → ℕ} {m : ℕ}

lemma variation_pair {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (t : ℕ → T) :
    dist (t i) (t j) ≤ variation m t := by
  have hh (u v : ℕ) (hu : u ≤ v) (hv : v ≤ m) :
      dist (t u) (t v) ≤ variation m t := by
    apply (dist_le_Ico_sum_dist t hu).trans
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun k hk => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hk).2 hv)
    · exact fun _ _ _ => dist_nonneg
  rcases le_total i j with h|h
  · exact hh _ _ h hj
  rw [dist_comm]; exact hh _ _ h hi

/-- Long paths have the same quantitative rigidity even when both
    endpoints are allowed off K. -/
theorem long_barrier (K : Set Z) (τ : Z → T) (hC : 0 ≤ C)
    (hflat : ∀ x ∈ K, ∀ y ∈ K, dist (τ x) (τ y) ≤ C * dist x y ^ exponent)
    (_hF : 0 ≤ F) (hR : 0 ≤ R) (hE : 0 < E)
    (hL : ∀ n : ℕ, (L n:ℝ) ≤ B*(1+(n:ℝ)^12)) :
    ∃ (M : ℝ) (ρ : ℕ → ℝ), 0 < M ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ (m : ℕ) (z k : ℕ → Z) (a : ℕ → ℝ), Samples K R F E L m z k a →
        ∀ i ≤ m, ∀ j ≤ m,
          dist (z i) (k i) ^ exponent + dist (τ (k i)) (τ (k j)) ≤ M * total m a + ρ m := by
  have hA := div_nonneg (Real.rpow_nonneg hR exponent) flat_pos.le
  let c := 1+2*C*3^exponent
  let r := remainder true L (cap R) flatRate
  have h₀ : Tendsto r atTop (𝓝 0) := remainder_tendsto hA flat_pos.le action_pos
    action_lt_one.le (scale_summable hL) _
  refine ⟨max 1 (mainCost L R C F E), fun n => c*r n,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), by simpa using h₀.const_mul c,?_⟩
  intro m z k a h i hi j hj
  have hs : ShortTest true L (cap R) E flatRate actionRate m (defect exponent z k) a := by
    intro hx
    contradiction
  have hh := obstruction exponent_pos.le hC
    (fun i hi => step_power dist_nonneg (h.bounded i hi) (h.step i hi))
    (t := τ ∘ k) (fun i hi => hflat _ (h.inK i hi.le) _ (h.inK (i+1) hi))
    h.positive (fun j hj => cap_bound R hR dist_nonneg (h.diameter j hj))
    hA hE flat_pos flat_lt_action action_lt_one.le (scale_summable hL)
    (h.full hR le_rfl) hs
  have hd : defect exponent z k i ≤ ∑ j ∈ range (m+1), defect exponent z k j :=
    single_le_sum (f := defect exponent z k)
      (fun _ _ => Real.rpow_nonneg dist_nonneg _) (mem_range.mpr (by omega))
  exact (add_le_add hd (variation_pair hi hj (τ ∘ k))).trans
    (hh.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (total_nonneg h.positive)) _))

#print axioms Barrier.long_barrier
end Barrier
