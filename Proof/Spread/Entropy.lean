module

public import Spread.LogBound
public import Spread.Pencil

/-! The entropy consequence for the standard three-qubit complete set.
Logarithms in the definition of entropies are converted to bits. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset

def entropy {X : Type} [Fintype X] (p : X → ℝ) :=
   (∑ i, -(p i) * Real.log (p i)) / Real.log 2

def uncertainty {K : Type} [Field K] [Fintype K] [System K] [DecidableEq K]
    (v : Vec K) := ∑ b, entropy (prob v b)

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

namespace Eight
open F8

theorem strong_squares {v : State} (hv : UnitState v) :
    3160 * (35 * powerSum v 3 - 3 * powerSum v 4 + 177/20 * G v - 960) =
      pencil v 79 190 + 3 * pencil v 0 1 := by
  linarith only [family_moments hv 79 190,family_moments hv 0 1]

theorem strong_moment {v : State} (hv : UnitState v) :
    13574/15 ≤ 35 * powerSum v 3 - 3 * powerSum v 4 := by
  linarith only [strong_squares hv,pencil_nonneg v 79 190,pencil_nonneg v 0 1,
    deficit_upper hv]

theorem prob_mass {v : State} (hv : UnitState v) :
    ∑ b, ∑ i, prob v b i = 9 := by
  simp only [normalization hv,sum_const,card_univ,nsmul_eq_mul,spread_count,mul_one]

open Minorant (A B C)

theorem entropy_minorant {v : State} (hv : UnitState v) :
    (3*Real.log 2+A)*9 + 8*B*2 +
      C * (35*powerSum v 3 - 3*powerSum v 4) ≤ uncertainty v * Real.log 2 := by
  have e : uncertainty v * Real.log 2 =
      ∑ b, ∑ i, -(prob v b i)*Real.log (prob v b i) := by
    simp only [uncertainty,entropy,←sum_div,div_mul_cancel₀ _ log2_pos.ne']
  rw [e]
  have h := sum_le_sum (s := (univ : Finset (Rows F8))) (fun b _ =>
    sum_le_sum (s := (univ : Finset F8)) (fun i _ =>
      Minorant.probability (p:=prob v b i) (Complex.normSq_nonneg _)))
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,prob_mass hv,collisions hv] at h
  unfold powerSum
  norm_num only [Nat.reduceSub]
  linarith only [h]

/-- Strict analytic lower bound for every unit vector of eight complex amplitudes. -/
theorem lower {v : State} (hv : UnitState v) :
    10091/500 < uncertainty v := by
  apply lt_of_mul_lt_mul_right _ log2_pos.le
  have w := mul_le_mul_of_nonneg_left (strong_moment hv) Minorant.C_pos.le
  linarith only [w,Minorant.arithmetic,entropy_minorant hv]

end Eight
end Spread
