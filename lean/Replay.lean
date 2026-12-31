import Depth

/-! Stability of the finite tests. The observed word is allowed to be
    different for each path. The estimate never compares two digit strings
    before the exact replay is known to satisfy all bounds. -/
noncomputable section
namespace Barrier
variable {J W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : J → W ≃ W} {T K : Set W} {δ : ℝ} {z : W}

lemma act_scale (g : AddressGeometry F K T) (z : W) (c : Op J) (x y : W) :
    dist (act F z c x) (act F z c y) * radix^(shift c) = dist x y := by
  have hb := radix_pos
  cases c with
  | idle => simp [act,shift]
  | plus => simp [act,shift,dist_add_right]
  | minus => simp [act,shift,sub_eq_add_neg,dist_add_right]
  | shrink =>
    simp only [act,shift,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),zpow_one]
    field_simp
  | grow =>
    simp only [act,shift,dist_smul₀,Real.norm_eq_abs,abs_of_pos hb,zpow_neg,zpow_one]
    field_simp
  | read j =>
    have h := g.scale j ((F j).symm x) ((F j).symm y)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    simpa [shift,act,mul_comm] using h.symm
  | back j =>
    simp only [act,shift,g.scale,zpow_one]
    field_simp

def trace (F : J → W ≃ W) (T : Set W) (z : W) (δ : ℝ) :
    List (Op J) → W → Prop
  | [], w => ‖w‖ ≤ 9
  | c::l, w => ‖w‖ ≤ 9 ∧
      (∀ y, dist y w ≤ 1/40 → check T c y) ∧
      ∃ w', dist (act F z c w) w' ≤ δ ∧ trace F T z δ l w'

lemma trace_bound {l : List (Op J)} {w : W}
    (h : trace F T z δ l w) : ‖w‖ ≤ 9 := by
  cases l
  · exact h
  · exact h.1

lemma next_error (g : AddressGeometry F K T) (c : Op J) (x y y' : W)
    (s D : ℤ) (i : ℕ) (hD : s + shift c ≤ D) (hδ : 0 ≤ δ)
    (h₁ : dist x y * radix^s ≤ i*δ*radix^D)
    (h₂ : dist (act F z c y) y' ≤ δ) :
    dist (act F z c x) y' * radix^(s+shift c) ≤ (i+1:ℕ)*δ*radix^D := by
  have hb := radix_pos
  apply (mul_le_mul_of_nonneg_right
    (dist_triangle (act F z c x) (act F z c y) y') (zpow_pos hb (s+shift c)).le).trans
  rw [add_mul]
  have h₃ : dist (act F z c x) (act F z c y) * radix^(s+shift c) =
      dist x y * radix^s := by
    rw [add_comm s, zpow_add₀ hb.ne',← mul_assoc,act_scale g]
  rw [h₃,Nat.cast_succ,add_mul,add_mul,one_mul]
  exact add_le_add h₁ (mul_le_mul h₂ (zpow_le_zpow_right₀ radix_one hD)
    (zpow_pos hb _).le hδ)

lemma replay_aux (g : AddressGeometry F K T) {all pre l : List (Op J)}
    {D : ℤ} {x y : W} (hall : all = pre++l)
    (hb : band all 0 D) (hδ : 0 ≤ δ)
    (hsmall : all.length * δ * radix^D ≤ 1/40)
    (herr : dist x y * radix^(debt pre) ≤ pre.length * δ * radix^D)
    (htr : trace F T z δ l y) : valid F T z l x := by
  induction l generalizing pre x y with
  | nil =>
    have hh := hb pre [] hall
    have hr := radix_pos
    have hs : dist x y ≤ 1/40 := by
      calc
        _ ≤ dist x y * radix^(debt pre) :=
          le_mul_of_one_le_right dist_nonneg (one_le_zpow₀ radix_one hh.1)
        _ ≤ _ := herr.trans (by simpa [hall] using hsmall)
    have hxy := dist_triangle x y (0:W)
    rw [dist_zero_right,dist_zero_right] at hxy
    exact show ‖x‖ ≤ 10 by linarith [trace_bound htr]
  | cons c l ih =>
    have hh := hb pre (c::l) hall
    have hr := radix_pos
    have hxD := (zpow_pos hr D).le
    have hl : pre.length ≤ all.length := by simp [hall]
    have hs : dist x y ≤ 1/40 := by
      calc
        _ ≤ dist x y * radix^(debt pre) :=
          le_mul_of_one_le_right dist_nonneg (one_le_zpow₀ radix_one hh.1)
        _ ≤ _ := herr.trans (le_trans (by gcongr) hsmall)
    obtain ⟨h₁,h₂,y',h₃,h₄⟩ := htr
    have hxy := dist_triangle x y (0:W)
    rw [dist_zero_right,dist_zero_right] at hxy
    have he : all = (pre++[c])++l := by simp [hall]
    have hh' := (hb _ _ he).2
    simp only [debt_app,debt_cons,debt_nil,add_zero] at hh'
    refine ⟨by linarith, h₂ _ hs, ih (pre := pre++[c]) (y := y') he ?_ h₄⟩
    simpa only [debt_app,debt_cons,debt_nil,add_zero,List.length_append,
      List.length_singleton] using next_error g c x y y' _ D pre.length hh' hδ herr h₃

def capacity (n : ℕ) := n+1+n/16

theorem robust_test (g : AddressGeometry F K T)
    {P Q : List J} {l : List (Op J)} {w : W}
    (h : Expand (raw P Q) l) (hlen : P.length = Q.length)
    (hl : l.length ≤ 4*P.length+4+P.length/16) (hδ : 0 ≤ δ)
    (hsmall : l.length * δ * radix^(capacity P.length) ≤ 1/40)
    (htr : trace F T z δ l w) :
    P = Q ∧ run F z l w = w ∧ ∃ x ∈ K, dist z x ≤ 12*(radix^P.length)⁻¹ := by
  have hb : band l 0 (capacity P.length) := by
    simpa [capacity] using h.depth hlen hl
  have hv := replay_aux g (pre := []) (x := w) (by simp : l = []++l) hb hδ
    (by simpa using hsmall) (by simp) htr
  exact h.accepted g hlen hv

#print axioms Barrier.robust_test
end Barrier
