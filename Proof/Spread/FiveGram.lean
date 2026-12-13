module

public import Spread.FivePositive

/-! Combine the seven weighted squares before checking the 67 by 67
matrix. Each weight is a natural number. Subdivision into row intervals
keeps the memory footprint of the kernel replay small. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open Finset
open Pack (Sound sumN)

abbrev Weights := List (ℕ × (ℕ → ℤ))
def dotGram : Weights → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | (w,z)::ws, i, j => (w:ℤ)*(z i*z j) + dotGram ws i j

def gramVal (n : ℕ) (p : ℕ → Pent) (ws : Weights) (v : State) :=
  ∑ i ∈ range n, ∑ j ∈ range n, (dotGram ws i j:ℝ) *
    Pent.moment v (merge (p i) (p j)) (merge (p j) (p i))

lemma gram_pos (n : ℕ) (p : ℕ → Pent) (ws : Weights) (v : State) :
    0 ≤ gramVal n p ws v := by
  induction ws with
  | nil => simp [gramVal,dotGram]
  | cons wz ws ih =>
    obtain ⟨w,z⟩ := wz
    have e : gramVal n p ((w,z)::ws) v =
        (w:ℝ)*normForm n p z v + gramVal n p ws v := by
      simp only [gramVal,normForm,dotGram,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        add_mul,mul_assoc,sum_add_distrib,mul_sum]
    rw [e]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _ _ _ _)) ih

def gramRow (n : ℕ) (p : ℕ → Pent) (ws : Weights) (i : ℕ) :=
  sumN n fun j =>
    (encode (merge (p i) (p j)) (merge (p j) (p i))).times (dotGram ws i j)

def gramCode (n : ℕ) (p : ℕ → Pent) (ws : Weights) := sumN n (gramRow n p ws)

lemma gram_sound (n : ℕ) (p : ℕ → Pent) (ws : Weights) (v : State) :
    Sound (indexValue v) (gramCode n p ws) (gramVal n p ws v) := by
  apply Pack.soundN;intro i
  apply Pack.soundN;intro j
  exact (encode_sound v _ _).mul _

lemma Pack.plus_assoc (a b c : Pack) : (a.plus b).plus c = a.plus (b.plus c) := by
  simp only [Pack.plus,add_assoc,Bool.and_assoc]

lemma sumN_split (s n : ℕ) (p : ℕ → Pack) :
    sumN (s+n) p = (sumN s p).plus (sumN n (fun i => p (s+i))) := by
  induction n with
  | zero =>
    simp only [sumN,Pack.plus,Pack.nil,Bool.and_true,add_zero]
  | succ n ih =>
    rw [←Nat.add_assoc,sumN,ih,Pack.plus_assoc,sumN]

end Spread.Eight.Five
