import Operations

noncomputable section
namespace Barrier
variable {J W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : J → W ≃ W} {T K : Set W}

/-- The geometric input of the self-similar arc. -/
structure AddressGeometry (F : J → W ≃ W) (K T : Set W) : Prop where
  scale : ∀ j x y, dist (F j x) (F j y) = radix⁻¹ * dist x y
  vertex : ∀ P : List J, code F P 0 ∈ K
  apart : ∀ P Q : List J, P.length = Q.length → P ≠ Q → ∀ w ∈ T,
    (radix^P.length)⁻¹ / 5 ≤ dist (code F P w) (code F Q w)

omit [NormedSpace ℝ W] in
lemma code_dist (g : AddressGeometry F K T) (P : List J) (x y : W) :
    dist (code F P x) (code F P y) = (radix^P.length)⁻¹ * dist x y := by
  induction P with
  | nil => simp [code]
  | cons j P ih =>
    change dist (F j (code F P x)) (F j (code F P y)) = _
    rw [g.scale, ih,List.length_cons,pow_succ]
    simp [mul_comm, mul_left_comm]

def down (P : List J) : List (Op J) :=
  List.replicate (P.length+1) .shrink ++ [.plus] ++ P.map .read

def up (P Q : List J) : List (Op J) :=
  Q.reverse.map .back ++ [.minus] ++ List.replicate (P.length+1) .grow

lemma equation_in (P : List J) (z w : W) :
    code F P (run F z (down P) w) = (radix^(P.length+1))⁻¹ • w + z := by
  unfold down
  rw [run_append, read_run,run_append,shrink_run,run_cons,run_nil]
  rfl

lemma equation_out (P Q : List J) (z w : W) :
    code F Q w = (radix^(P.length+1))⁻¹ • run F z (up P Q) w + z := by
  unfold up
  rw [run_append,grow_run,run_append,back_run,run_cons,run_nil]
  have hp := pow_ne_zero (P.length+1) radix_pos.ne'
  rw [inv_smul_smul₀ hp]
  exact (sub_add_cancel _ _).symm

lemma tube_of_diff {P Q : List J} (hlen : P.length = Q.length) (hne : P ≠ Q)
    {z w : W} (h : valid F T z (up P Q) w) : w ∈ T := by
  have hn : Q.reverse ≠ [] := by
    intro he
    have hq : Q = [] := by simpa using he
    have hp : P = [] := List.length_eq_zero_iff.mp (by simpa [hq] using hlen)
    exact hne (hp.trans hq.symm)
  unfold up at h
  cases hq : Q.reverse with
  | nil => exact False.elim (hn hq)
  | cons j l =>
    rw [hq] at h
    exact h.2.1

lemma small_perturb {n : ℕ} (z w : W) (hw : ‖w‖ ≤ 10) :
    dist ((radix^(n+1))⁻¹ • w + z) z ≤ (radix^n)⁻¹ / 20 := by
  have hb := radix_pos
  rw [dist_eq_norm, add_sub_cancel_right, norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ ≤ (radix^(n+1))⁻¹ * 10 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (radix^n)⁻¹ * (10/radix) := by rw [pow_succ]; field_simp
    _ ≤ (radix^n)⁻¹ * (1/20) :=
      mul_le_mul_of_nonneg_left (by norm_num [radix]) (by positivity)
    _ = _ := by ring

/-- An accepted flat word must return by precisely the same digits. -/
theorem valid_raw {P Q : List J} {z w : W} (g : AddressGeometry F K T)
    (hlen : P.length = Q.length) (h : valid F T z (raw P Q) w) :
    P = Q ∧ run F z (raw P Q) w = w ∧
      ∃ k ∈ K, dist z k ≤ 12 * (radix^P.length)⁻¹ := by
  have hb := radix_pos
  let u := run F z (down P) w
  let v := run F z (up P Q) u
  have hr : run F z (raw P Q) w = v := run_append F z (down P) (up P Q) w
  have hw := valid_start _ _ _ _ _ h
  have hv : ‖v‖ ≤ 10 := hr ▸ valid_end _ _ _ _ _ h
  have h' := (valid_append F T z (down P) (up P Q) w).mp h
  have hu : ‖u‖ ≤ 10 := valid_end _ _ _ _ _ h'.1
  have hin : code F P u = _ := equation_in (F := F) P z w
  have hout : code F Q u = (radix^(P.length+1))⁻¹ • v + z := equation_out P Q z u
  have h₁ : dist (code F P u) z ≤ (radix^P.length)⁻¹/20 := by
    rw [hin]; exact small_perturb z w hw
  have h₂ : dist (code F Q u) z ≤ (radix^P.length)⁻¹/20 := by
    rw [hout]; exact small_perturb z v hv
  have he : P = Q := by
    by_contra hn
    have h₃ := g.apart P Q hlen hn u (tube_of_diff hlen hn h'.2)
    rw [dist_comm (code F Q u)] at h₂
    have hp : 0 < (radix^P.length)⁻¹ := by positivity
    linarith only [h₁,h₂,h₃,hp,dist_triangle (code F P u) z (code F Q u)]
  refine ⟨he,?_,code F P 0,g.vertex P,?_⟩
  · rw [hr]
    have hev : (radix^(P.length+1))⁻¹ • v = (radix^(P.length+1))⁻¹ • w := by
      apply add_right_cancel (b := z)
      rw [← hin,← hout,he]
    exact (smul_right_injective W (show (radix^(P.length+1))⁻¹ ≠ 0 by positivity)) hev
  · have hh := dist_triangle z (code F P u) (code F P 0)
    rw [dist_comm z (code F P u), code_dist g,dist_zero_right] at hh
    have hp : 0 < (radix^P.length)⁻¹ := by positivity
    linarith only [hh,h₁,hp,mul_le_mul_of_nonneg_left hu hp.le]

end Barrier
