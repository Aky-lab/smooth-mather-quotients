import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! The reversible words of the construction. All vector and digit types
    are parameters. The small number of coordinates is irrelevant here. -/
noncomputable section
namespace Barrier

def radix : ℝ := 65536
lemma radix_pos : 0 < radix := by norm_num [radix]
lemma radix_one : 1 ≤ radix := by norm_num [radix]

inductive Op (J : Type*) where
  | idle | shrink | grow | plus | minus | read (j : J) | back (j : J)
deriving DecidableEq

variable {J W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def code (F : J → W ≃ W) (P : List J) (w : W) : W :=
  P.foldr (fun j y => F j y) w

def act (F : J → W ≃ W) (z : W) : Op J → W → W
  | .idle, w => w
  | .shrink, w => radix⁻¹ • w
  | .grow, w => radix • w
  | .plus, w => w + z
  | .minus, w => w - z
  | .read j, w => (F j).symm w
  | .back j, w => F j w

def run (F : J → W ≃ W) (z : W) (l : List (Op J)) (w : W) : W :=
  l.foldl (fun u c => act F z c u) w

def raw (P Q : List J) : List (Op J) :=
  List.replicate (P.length+1) .shrink ++ [.plus] ++ P.map .read ++
  (Q.reverse.map .back ++ [.minus] ++ List.replicate (P.length+1) .grow)

def check (T : Set W) : Op J → W → Prop
  | .back _, w => w ∈ T
  | _, _ => True

/-- All input and output states lie in the enlarged ball, and every
    back operation starts in the enlarged tube. -/
def valid (F : J → W ≃ W) (T : Set W) (z : W) :
    List (Op J) → W → Prop
  | [], w => ‖w‖ ≤ 10
  | c :: l, w => ‖w‖ ≤ 10 ∧ check T c w ∧ valid F T z l (act F z c w)

variable (F : J → W ≃ W) (T : Set W) (z : W)
    (l l₁ l₂ : List (Op J)) (c : Op J) (w : W)

@[simp] lemma run_nil : run F z [] w = w := rfl
@[simp] lemma run_cons :
    run F z (c::l) w = run F z l (act F z c w) := rfl
lemma run_append : run F z (l₁++l₂) w = run F z l₂ (run F z l₁ w) := by
  simp [run,List.foldl_append]

lemma valid_start (h : valid F T z l w) : ‖w‖ ≤ 10 := by
  cases l
  · exact h
  · exact h.1

lemma valid_end (h : valid F T z l w) : ‖run F z l w‖ ≤ 10 := by
  induction l generalizing w with
  | nil => exact h
  | cons c l ih => exact ih _ h.2.2

lemma valid_append :
    valid F T z (l₁++l₂) w ↔
      valid F T z l₁ w ∧ valid F T z l₂ (run F z l₁ w) := by
  induction l₁ generalizing w with
  | nil =>
    simp only [List.nil_append, valid, run_nil]
    exact ⟨fun h => ⟨valid_start F T z _ _ h,h⟩,fun h => h.2⟩
  | cons c l ih => simp only [List.cons_append,valid,run_cons,ih,and_assoc]

lemma shrink_run (n : ℕ) :
    run F z (List.replicate n .shrink) w = (radix^n)⁻¹ • w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,run_cons,ih]
    simp [act,smul_smul,pow_succ,mul_comm]

lemma grow_run (n : ℕ) :
    run F z (List.replicate n .grow) w = radix^n • w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,run_cons,ih]
    simp [act,smul_smul,pow_succ]

lemma read_run (P : List J) : code F P (run F z (P.map .read) w) = w := by
  induction P generalizing w with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,run_cons]
    change F i (code F l (run F z (List.map Op.read l) ((F i).symm w))) = w
    rw [ih,Equiv.apply_symm_apply]

lemma back_run (Q : List J) :
    run F z (Q.reverse.map .back) w = code F Q w := by
  induction Q with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,List.map_append,run_append,ih]
    rfl

lemma raw_size (P Q : List J) (h : P.length = Q.length) :
    (raw P Q).length = 4*P.length+4 := by
  simp [raw]
  omega

end Barrier
