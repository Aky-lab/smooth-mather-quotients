import Exact

noncomputable section
namespace Barrier
variable {J W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : J → W ≃ W} {T K : Set W}

/-- A derivation from the flat list (left) to the observed list (right).
    Insertions have arbitrary depth. A call may have arbitrary digit choices
    on each side. No consistency is assumed beyond equal counts. -/
inductive Expand : List (Op J) → List (Op J) → Prop where
  | keep (l) : Expand l l
  | idle : Expand [] [.idle]
  | join {l₁ r₁ l₂ r₂} : Expand l₁ r₁ → Expand l₂ r₂ →
      Expand (l₁++l₂) (r₁++r₂)
  | call {P Q : List J} {l} : P.length = Q.length →
      Expand (raw P Q) l → Expand [] l

namespace Expand

lemma sublist {l r : List (Op J)} (h : Expand l r) : l.Sublist r := by
  induction h with
  | keep => exact List.Sublist.refl _
  | idle => exact List.nil_sublist _
  | join _ _ h₁ h₂ => exact h₁.append h₂
  | call => exact List.nil_sublist _

theorem erase (g : AddressGeometry F K T) {z w : W} {l r : List (Op J)}
    (h : Expand l r) (hv : valid F T z r w) :
    valid F T z l w ∧ run F z l w = run F z r w := by
  induction h generalizing w with
  | keep => exact ⟨hv,rfl⟩
  | idle => exact ⟨hv.1,rfl⟩
  | join _ _ ih₁ ih₂ =>
    rw [valid_append] at hv
    obtain ⟨hl,he⟩ := ih₁ hv.1
    obtain ⟨hr,he'⟩ := ih₂ hv.2
    rw [valid_append, run_append, run_append, he]
    exact ⟨⟨hl,hr⟩,he'⟩
  | call hlen _ ih =>
    obtain ⟨hx,he⟩ := ih hv
    exact ⟨valid_start _ _ _ _ _ hv, (valid_raw g hlen hx).2.1.symm.trans he⟩

theorem accepted (g : AddressGeometry F K T) {z w : W} {P Q : List J}
    {r : List (Op J)} (h : Expand (raw P Q) r)
    (hlen : P.length = Q.length) (hv : valid F T z r w) :
    P = Q ∧ run F z r w = w ∧ ∃ x ∈ K, dist z x ≤ 12*(radix^P.length)⁻¹ := by
  obtain ⟨h₁,h₂⟩ := h.erase g hv
  obtain ⟨h₃,h₄,h₅⟩ := valid_raw g hlen h₁
  exact ⟨h₃,h₂.symm.trans h₄,h₅⟩

end Expand

#print axioms Barrier.Expand.accepted
end Barrier
