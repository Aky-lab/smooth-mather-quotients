import Replay
import Shape

noncomputable section
namespace Barrier

variable {J W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : J → W ≃ W} {T K : Set W} {δ : ℝ} {z : W}

def phrase (c : ℕ → J) (s : ℕ) : ℕ → List J
  | 0 => []
  | n+1 => c s :: phrase c (s+1) n

@[simp] lemma phrase_length (c : ℕ → J) (s n : ℕ) :
    (phrase c s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [phrase,ih]

lemma phrase_get (c : ℕ → J) (s n i : ℕ) (h : i < (phrase c s n).length) :
    (phrase c s n)[i] = c (s+i) := by
  induction n generalizing s i with
  | zero => simp at h
  | succ n ih =>
    cases i with
    | zero => simp [phrase]
    | succ i =>
      have hh : i < (phrase c (s+1) n).length := by simpa using h
      simpa only [phrase,List.getElem_cons_succ, show s+1+i = s+i.succ by omega]
        using ih (s+1) i hh

lemma phrase_map {U : Type*} (c : ℕ → J) (f : J → U) (s n : ℕ) :
    (phrase c s n).map f = phrase (f ∘ c) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [phrase,ih]

lemma input_trace {w : ℕ → W} {c : ℕ → Op J} {s n : ℕ}
    (h₁ : ∀ i ≤ n, ‖w (s+i)‖ ≤ 9)
    (h₂ : ∀ i < n, ∀ y, dist y (w (s+i)) ≤ 1/40 → check T (c (s+i)) y)
    (h₃ : ∀ i < n, dist (act F z (c (s+i)) (w (s+i))) (w (s+i+1)) ≤ δ) :
    trace F T z δ (phrase c s n) (w s) := by
  induction n generalizing s with
  | zero => exact h₁ 0 le_rfl
  | succ n ih =>
    rw [phrase]
    refine ⟨h₁ 0 (Nat.zero_le _),h₂ 0 (Nat.succ_pos _),
      w (s+1), h₃ 0 (Nat.succ_pos _),ih ?_ ?_ ?_⟩
    · intro i hi
      rw [show s+1+i = s+(i+1) by omega]
      exact h₁ _ (by omega)
    · intro i hi
      rw [show s+1+i = s+(i+1) by omega]
      exact h₂ _ (by omega)
    · intro i hi
      rw [show s+1+i = s+(i+1) by omega]
      exact h₃ _ (by omega)

lemma act_parameter (F : J → W ≃ W) (w z z' : W) (c : Op J) :
    dist (act F z c w) (act F z' c w) ≤ dist z z' := by
  cases c <;> simp [act,sub_eq_add_neg,dist_nonneg,dist_add_left]

/-- Robust detection in an observed, possibly nested word. -/
theorem phrase_test (g : AddressGeometry F K T)
    {w : ℕ → W} {c : ℕ → Op J} {s l n : ℕ}
    (h : shaped n (phrase c s l)) (hl : l ≤ 4*n+4+n/16) (hδ : 0 ≤ δ)
    (hsmall : l * δ * radix^(capacity n) ≤ 1/40)
    (h₁ : ∀ i ≤ l, ‖w (s+i)‖ ≤ 9)
    (h₂ : ∀ i < l, ∀ y, dist y (w (s+i)) ≤ 1/40 → check T (c (s+i)) y)
    (h₃ : ∀ i < l, dist (act F z (c (s+i)) (w (s+i))) (w (s+i+1)) ≤ δ) :
    ∃ x ∈ K, dist z x ≤ 12*(radix^n)⁻¹ := by
  obtain ⟨P,Q,hp,hq,hw⟩ := recover h
  have hh := robust_test g hw (hp.trans hq.symm) (by simpa only [hp,phrase_length] using hl)
    hδ (by simpa only [hp,phrase_length] using hsmall) (input_trace h₁ h₂ h₃)
  rw [hp] at hh
  exact hh.2.2

end Barrier
