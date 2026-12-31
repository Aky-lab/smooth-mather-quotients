import Nested

/-! Prefix sums of contraction exponents. A partial product can expand
    by a factor determined by depth, not the number of letters. -/
namespace Barrier
variable {J : Type*}

def shift : Op J → ℤ
  | .idle | .plus | .minus => 0
  | .shrink | .back _ => 1
  | .grow | .read _ => -1

def debt (l : List (Op J)) : ℤ := (l.map shift).sum
@[simp] lemma debt_nil : debt ([] : List (Op J)) = 0 := rfl
@[simp] lemma debt_cons (c : Op J) (l : List (Op J)) :
    debt (c::l) = shift c + debt l := by simp [debt]
@[simp] lemma debt_app (l r : List (Op J)) :
    debt (l++r) = debt l + debt r := by simp [debt]

@[simp] lemma debt_rep (c : Op J) (n : ℕ) :
    debt (List.replicate n c) = (n:ℤ)*shift c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,debt_cons,ih]
    push_cast
    ring

@[simp] lemma debt_read (P : List J) :
    debt (P.map .read) = -(P.length:ℤ) := by
  induction P with
  | nil => simp
  | cons j P ih => rw [List.map_cons,debt_cons,ih]; simp [shift]

@[simp] lemma debt_back (P : List J) :
    debt (P.map .back) = (P.length:ℤ) := by
  induction P with
  | nil => simp
  | cons j P ih => rw [List.map_cons,debt_cons,ih]; simp [shift]; omega

lemma raw_balanced {P Q : List J} (h : P.length = Q.length) :
    debt (raw P Q) = 0 := by
  simp [raw,shift,-List.map_reverse]
  omega

lemma debt_abs (l : List (Op J)) : -(l.length:ℤ) ≤ debt l ∧ debt l ≤ l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have : (-1:ℤ) ≤ shift c ∧ shift c ≤ 1 := by cases c <;> simp [shift]
    rw [List.length_cons, debt_cons]
    omega

/-- All prefix depths are between x and y. -/
def band (l : List (Op J)) (x y : ℤ) := ∀ u v, l = u++v → x ≤ debt u ∧ debt u ≤ y

lemma band_increasing {l : List (Op J)} (h : debt l = (l.length:ℤ)) :
    band l 0 (l.length:ℤ) := by
  intro u v huv
  rw [huv,debt_app,List.length_append] at h
  rw [huv,List.length_append]
  have := debt_abs v
  have := debt_abs u
  omega

lemma band_decreasing {l : List (Op J)} (h : debt l = -(l.length:ℤ)) :
    band l (-(l.length:ℤ)) 0 := by
  intro u v huv
  rw [huv,debt_app,List.length_append] at h
  rw [huv,List.length_append]
  have := debt_abs v
  have := debt_abs u
  omega

lemma band_one (a : Op J) (ha : shift a = 0) : band [a] 0 0 := by
  intro u v huv
  cases u with
  | nil => simp
  | cons b l =>
    simp at huv
    simp [← huv.1,huv.2.1,ha]

lemma band_add {l r : List (Op J)} {x y s t : ℤ}
    (hl : band l x y) (hr : band r s t)
    (lo : x ≤ debt l + s) (hi : debt l + t ≤ y) : band (l++r) x y := by
  intro u v huv
  rcases List.append_eq_append_iff.mp huv with ⟨p,h₁,h₂⟩|⟨p,h₁,_⟩
  · rw [h₁,debt_app]
    have := hr p v h₂
    omega
  · exact hl _ _ h₁

lemma raw_band {P Q : List J} (h : P.length = Q.length) :
    band (raw P Q) 0 ((P.length:ℤ)+1) := by
  have hs : band (List.replicate (P.length+1) (.shrink : Op J)) 0 ((P.length:ℤ)+1) := by
    simpa using band_increasing
      (l := List.replicate (P.length+1) (.shrink : Op J)) (by simp [shift,-List.map_reverse])
  have hg : band (List.replicate (P.length+1) (.grow : Op J)) (-((P.length:ℤ)+1)) 0 := by
    simpa using band_decreasing
      (l := List.replicate (P.length+1) (.grow : Op J)) (by simp [shift,-List.map_reverse])
  have hr := band_decreasing (l := P.map Op.read) (by simp)
  have hb := band_increasing (l := Q.reverse.map Op.back) (by rw [debt_back,List.length_map])
  have hp := band_one (Op.plus (J := J)) rfl
  have hm := band_one (Op.minus (J := J)) rfl
  have hs' := band_add hs hp (by simp [shift,-List.map_reverse]; omega) (by simp [shift,-List.map_reverse])
  have hs'' := band_add hs' hr (by simp [shift,-List.map_reverse]) (by simp [shift,-List.map_reverse])
  have hs₃ := band_add hs'' hb (by simp [shift,-List.map_reverse]) (by simp [shift,-List.map_reverse]; omega)
  have hs₄ := band_add hs₃ hm (by simp [shift,-List.map_reverse]; omega) (by simp [shift,-List.map_reverse]; omega)
  have hs₅ := band_add hs₄ hg (by simp [shift,-List.map_reverse]; omega) (by simp [shift,-List.map_reverse]; omega)
  simpa only [raw,List.append_assoc] using hs₅

namespace Expand

variable {l r : List (Op J)}

lemma same_debt (h : Expand l r) : debt r = debt l := by
  induction h with
  | keep => rfl
  | idle => simp [shift]
  | join _ _ ih ih' => rw [debt_app,ih,ih',debt_app]
  | call hlen _ ih => rw [ih,raw_balanced hlen,debt_nil]

/-- Every prefix of an expanded word is within the number of extra letters
    above the depth of a prefix of the original word, and never below it. -/
theorem prefix_bound (h : Expand l r) (u v : List (Op J)) (huv : r = u++v) :
    ∃ a b, l = a++b ∧ debt a ≤ debt u ∧
        debt u ≤ debt a + (r.length:ℤ) - (l.length:ℤ) := by
  induction h generalizing u v with
  | keep => exact ⟨u,v,huv,le_rfl,by omega⟩
  | idle =>
    have hh := band_one (Op.idle (J := J)) rfl u v huv
    refine ⟨[],[],rfl,?_,?_⟩ <;> simp only [debt_nil, List.length_nil, List.length_singleton] <;> omega
  | @join l₁ r₁ l₂ r₂ h₁ h₂ ih₁ ih₂ =>
    have hd := h₁.same_debt
    have hl := h₁.sublist.length_le
    have hr := h₂.sublist.length_le
    rcases List.append_eq_append_iff.mp huv with ⟨p,hu,hp⟩|⟨p,hp,_⟩
    · obtain ⟨a,b,he,h₃,h₄⟩ := ih₂ p v hp
      refine ⟨l₁++a,b,by rw [he,List.append_assoc],?_,?_⟩ <;>
        simp only [hu,debt_app,List.length_append] <;> omega
    · obtain ⟨a,b,he,h₃,h₄⟩ := ih₁ u p hp
      refine ⟨a,b++l₂,by rw [he,List.append_assoc],h₃,?_⟩
      simp only [List.length_append]
      omega
  | @call P Q l hlen _ ih =>
    obtain ⟨a,b,he,h₃,_⟩ := ih u v huv
    have h₄ := (raw_band hlen a b he).1
    have h₅ := (debt_abs u).2
    exact ⟨[],[],rfl,h₄.trans h₃,by simp [huv]; omega⟩

theorem depth {P Q : List J} (h : Expand (raw P Q) r)
    (hlen : P.length = Q.length)
    (hr : r.length ≤ 4*P.length+4+P.length/16) :
    band r 0 ((P.length:ℤ)+1+(P.length/16:ℕ)) := by
  intro u v huv
  obtain ⟨a,b,he,h₁,h₂⟩ := h.prefix_bound u v huv
  have h₃ := raw_band hlen a b he
  rw [raw_size P Q hlen] at h₂
  omega

end Expand
#print axioms Barrier.Expand.depth
end Barrier
