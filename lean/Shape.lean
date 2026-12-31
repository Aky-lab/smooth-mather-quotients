import Nested

namespace Barrier
variable {J : Type*}

def shape : Op J → Op Unit
  | .idle => .idle
  | .grow => .grow
  | .shrink => .shrink
  | .plus => .plus
  | .minus => .minus
  | .read _ => .read ()
  | .back _ => .back ()

lemma same_type {l : List (Op J)} {n : ℕ} {a : Op J} {a' : Op Unit}
    (h : l.map shape = List.replicate n a')
    (hh : ∀ b : Op J, shape b = a' → b = a) :
    l = List.replicate n a := by
  obtain ⟨hl,hm⟩ := List.eq_replicate_iff.mp h
  exact List.eq_replicate_iff.mpr ⟨by simpa using hl, fun b hb => hh b (hm _ (List.mem_map_of_mem hb))⟩

lemma one_type {l : List (Op J)} {a : Op J} {a' : Op Unit}
    (h : l.map shape = [a'])
    (hh : ∀ b : Op J, shape b = a' → b = a) : l = [a] :=
  same_type (n := 1) h hh

lemma same_letter {l : List (Op J)} {P : List Unit}
    (f : J → Op J) (f' : Unit → Op Unit)
    (hh : ∀ b : Op J, shape b = f' () → ∃ j, b = f j)
    (h : l.map shape = P.map f') :
    ∃ Q : List J, Q.length = P.length ∧ l = Q.map f := by
  induction P generalizing l with
  | nil => exact ⟨[],rfl,by simpa using h⟩
  | cons j P ih =>
    rw [List.map_cons] at h
    obtain ⟨b,t,he,hb,ht⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨x,hx⟩ := hh b hb
    obtain ⟨Q,hQ,hQ'⟩ := ih ht
    exact ⟨x::Q,by simp [hQ],by simp [he,hx,hQ']⟩

lemma raw_letters {l : List (Op J)} {P Q : List Unit}
    (h : l.map shape = raw P Q) :
    ∃ p q : List J, p.length = P.length ∧ q.length = Q.length ∧ l = raw p q := by
  unfold raw at h
  obtain ⟨d,u,he,hd,hu⟩ := List.map_eq_append_iff.mp h
  obtain ⟨c,r,h₁,hc,hr⟩ := List.map_eq_append_iff.mp hd
  obtain ⟨m,a,h₂,hm,ha⟩ := List.map_eq_append_iff.mp hc
  obtain ⟨c',e,h₃,hc',he'⟩ := List.map_eq_append_iff.mp hu
  obtain ⟨t,b,h₄,ht,hb⟩ := List.map_eq_append_iff.mp hc'
  have hm' : m = List.replicate (P.length+1) .shrink :=
    same_type hm (by intro x; cases x <;> simp [shape])
  have he'' : e = List.replicate (P.length+1) .grow :=
    same_type he' (by intro x; cases x <;> simp [shape])
  have ha' : a = [.plus] := one_type ha (by intro x; cases x <;> simp [shape])
  have hb' : b = [.minus] := one_type hb (by intro x; cases x <;> simp [shape])
  obtain ⟨p,hp,hp'⟩ := same_letter Op.read Op.read (by intro x; cases x <;> simp [shape]) hr
  obtain ⟨q,hq,hq'⟩ := same_letter Op.back Op.back (by intro x; cases x <;> simp [shape]) ht
  exact ⟨p,q.reverse,hp,by simpa using hq,
    by simp only [he,h₁,h₂,h₃,h₄,hm',he'',ha',hb',hp',hq',raw,hp,List.reverse_reverse]⟩

/-- Type constraints are sufficient. No equality of letters is used to
    recognize nested words, including in the interior calls. -/
theorem lift_shape {l r : List (Op Unit)} {v : List (Op J)}
    (h : Expand l r) (hv : v.map shape = r) :
    ∃ u, u.map shape = l ∧ Expand u v := by
  induction h generalizing v with
  | keep => exact ⟨v,hv,Expand.keep _⟩
  | idle =>
    have he : v = [.idle] := one_type hv (by intro x; cases x <;> simp [shape])
    exact ⟨[],rfl,he.symm ▸ Expand.idle⟩
  | join _ _ ih₁ ih₂ =>
    obtain ⟨v₁,v₂,he,h₁,h₂⟩ := List.map_eq_append_iff.mp hv
    obtain ⟨u₁,hu₁,hh₁⟩ := ih₁ h₁
    obtain ⟨u₂,hu₂,hh₂⟩ := ih₂ h₂
    exact ⟨u₁++u₂,by rw [List.map_append,hu₁,hu₂],he.symm ▸ hh₁.join hh₂⟩
  | call hlen _ ih =>
    obtain ⟨u,hu,hh⟩ := ih hv
    obtain ⟨p,q,hp,hq,he⟩ := raw_letters hu
    rw [he] at hh
    exact ⟨[],rfl,Expand.call (hp.trans (hlen.trans hq.symm)) hh⟩

def shaped (n : ℕ) (l : List (Op J)) : Prop :=
  Expand (raw (List.replicate n ()) (List.replicate n ())) (l.map shape)

lemma recover {n : ℕ} {l : List (Op J)} (h : shaped n l) :
    ∃ p q : List J, p.length = n ∧ q.length = n ∧ Expand (raw p q) l := by
  obtain ⟨u,hu,hh⟩ := lift_shape h (v := l) rfl
  obtain ⟨p,q,hp,hq,he⟩ := raw_letters hu
  rw [he] at hh
  exact ⟨p,q,by simpa using hp,by simpa using hq,hh⟩
end Barrier
