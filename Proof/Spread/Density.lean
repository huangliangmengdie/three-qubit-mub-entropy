module

public import Spread.Minimum
public import Spread.Simplex
public import Spread.DensityCore
/-! Measurement probabilities of a positive semidefinite matrix. -/
@[expose] public section
noncomputable section
namespace Spread.Density
open Finset
open scoped ComplexOrder ComplexConjugate
variable {K : Type} [Fintype K] [DecidableEq K] {M : DM K}
variable [Field K] [System K]

def entry (M : DM K) (b : Rows K) (k : K) :=
  ∑ i, ∑ j, conj (ket b k i) * M i j * ket b k j

def distribution (M : DM K) (b : Rows K) (k : K) := (entry M b k).re

def total (M : DM K) := ∑ b, entropy (distribution M b)

lemma entry_projector (v : Vec K) (b : Rows K) (k : K) :
    entry (projector v) b k = (prob v b k:ℂ) := by
  rw [entry,prob,Complex.normSq_eq_conj_mul_self,pair_flip,mul_comm]
  simp only [pair,projector,Matrix.vecMulVec_apply]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma pure_distribution (v : Vec K) (b : Rows K) : distribution (projector v) b = prob v b := by
  funext k
  rw [distribution,entry_projector,Complex.ofReal_re]

lemma pure_total (v : Vec K) : total (projector v) = uncertainty v := by
  simp [total,pure_distribution,uncertainty]

namespace Valid
variable (h : Valid M)

lemma entry_mixed (b : Rows K) (k : K) :
    entry M b k = ∑ i, (h.w i : ℂ) * (prob (h.vec i) b k : ℂ) := by
  simp only [←entry_projector,entry]
  simp_rw [h.decompose]
  simp only [mul_sum,sum_mul]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  exact sum_congr rfl fun i _ => by ring

lemma probability (b : Rows K) :
    distribution M b = ∑ i, h.w i • prob (h.vec i) b := by
  funext k
  rw [distribution,h.entry_mixed,Complex.re_sum,Finset.sum_apply]
  simp

end Valid
end Spread.Density
