import Barrier

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Barrier

def radiusRate : ℝ := (1/2:ℝ)^16
def actionRate : ℝ := (1/2:ℝ)^35
def flatRate : ℝ := (1/2:ℝ)^36
def exponent : ℝ := 9/4

lemma radius_pos : 0 < radiusRate := by unfold radiusRate; positivity
lemma action_pos : 0 < actionRate := by unfold actionRate; positivity
lemma flat_pos : 0 < flatRate := by unfold flatRate; positivity
lemma exponent_pos : 0 < exponent := by unfold exponent; positivity
lemma action_lt_one : actionRate < 1 := by norm_num [actionRate]
lemma flat_lt_action : flatRate < actionRate := by norm_num [flatRate,actionRate]

lemma radius_power : radiusRate ^ exponent = flatRate := by
  unfold radiusRate exponent flatRate
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

lemma scale_summable {L : ℕ → ℕ} {B : ℝ}
    (hL : ∀ n : ℕ, (L n:ℝ) ≤ B*(1+(n:ℝ)^12)) :
    Summable fun n : ℕ => (flatRate/actionRate)^n * (2*(L n:ℝ)+1) := by
  exact polynomial_summability (div_pos flat_pos action_pos).le
    ((div_lt_one action_pos).mpr flat_lt_action) hL

variable {Z : Type*} [PseudoMetricSpace Z]
    {F B C R E : ℝ} {a : ℕ → ℝ} {z k : ℕ → Z}
    {L : ℕ → ℕ} {m : ℕ}

lemma step_power {R x a : ℝ} (hx : 0 ≤ x) (hR : x ≤ R) (ha : x^2 ≤ F*a) :
    x ^ exponent ≤ R^(exponent-2)*F*a := by
  have he : 0 ≤ exponent-2 := by norm_num [exponent]
  calc
    x ^ exponent = x^(exponent-2) * x^2 := by
      conv_lhs => rw [show exponent = exponent-2+2 by ring]
      rw [Real.rpow_add_of_nonneg hx he (by norm_num)]
      norm_num
    _ ≤ R^(exponent-2) * (F*a) := by
      apply mul_le_mul (Real.rpow_le_rpow hx hR he) ha (sq_nonneg _)
      exact Real.rpow_nonneg (hx.trans hR) _
    _ = _ := by ring

/-- Uniform displacement bound on a block of at most l steps. -/
lemma move {l n : ℕ} (hF : 0 ≤ F) (ha : ∀ i < m, 0 ≤ a i)
    (hstep : ∀ i < m, dist (z i) (z (i+1)) ^ 2 ≤ F*a i)
    (hc : total m a ≤ E*actionRate^n) (hm : m ≤ l) (j : ℕ) (hj : j ≤ m) :
    dist (z 0) (z j) ≤ (l:ℝ)*Real.sqrt (F*(E*actionRate^n)) := by
  apply (dist_le_range_sum_dist z j).trans
  have hh (i : ℕ) (hi : i ∈ range j) :
      dist (z i) (z (i+1)) ≤ Real.sqrt (F*(E*actionRate^n)) := by
    have him : i < m := lt_of_lt_of_le (mem_range.mp hi) hj
    have h₁ : a i ≤ total m a :=
      single_le_sum (f := a) (fun u hu => ha u (mem_range.mp hu)) (mem_range.mpr him)
    exact Real.le_sqrt_of_sq_le ((hstep i him).trans
      (mul_le_mul_of_nonneg_left (h₁.trans hc) hF))
  apply (sum_le_sum hh).trans
  rw [sum_const, nsmul_eq_mul,card_range]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.trans hm) (Real.sqrt_nonneg _)

/-- The polynomial factor does not defeat the extra three binary digits
    in the squared displacement estimate. -/
lemma uniform_radius (hF : 0 ≤ F) (hE : 0 < E)
    (hL : ∀ n : ℕ, (L n:ℝ) ≤ B*(1+(n:ℝ)^12)) (R : ℝ) :
    ∃ R' : ℝ, R ≤ R' ∧ ∀ n, (L n:ℝ)*Real.sqrt (F*(E*actionRate^n)) ≤
      R'*radiusRate^n := by
  have hr := radius_pos
  have ha := action_pos
  let s := Real.sqrt actionRate / radiusRate
  have hs : 0 ≤ s := div_nonneg (Real.sqrt_nonneg _) hr.le
  have hs' : s < 1 := by
    apply (div_lt_one hr).mpr
    rw [Real.sqrt_lt ha.le hr.le]
    norm_num [radiusRate,actionRate]
  have hsum := polynomial_summability hs hs' hL
  let P := ∑' n, s^n * (2*(L n:ℝ)+1)
  refine ⟨max R (Real.sqrt (F*E)*P), le_max_left _ _, ?_⟩
  intro n
  have hb : (L n:ℝ)*s^n ≤ P := by
    have hh : s^n * (2*(L n:ℝ)+1) ≤ P :=
      hsum.le_tsum n (fun i _ => by positivity)
    have h₁ : (L n:ℝ) ≤ 2*(L n:ℝ)+1 := by linarith [(Nat.cast_nonneg (α := ℝ) (L n))]
    exact (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hs n)).trans (by rwa [mul_comm])
  rw [← mul_assoc F E,Real.sqrt_mul (mul_nonneg hF hE.le),show Real.sqrt (actionRate^n) = (Real.sqrt actionRate)^n by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul ha.le, mul_comm, Real.rpow_mul_natCast ha.le]]
  calc
    _ = Real.sqrt (F*E) * ((L n:ℝ)*s^n) * radiusRate^n := by
      unfold s
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans (le_max_right _ _))
      (pow_nonneg hr.le _)
end Barrier
