module

public import Spread.Moments
public import Spread.Permute

/-! Evaluation of the computational-basis part of the kernel. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Quad
open F8 Finset
open scoped ComplexConjugate

lemma sum_char (z : F8) : (∑ x, (c (z*x) : ℂ)) = 8 * hit (z=0) := by
  rw [←Complex.ofReal_sum,c_sum,dimension]
  by_cases h : z = 0 <;> norm_num [hit,h]

def pd (v : State) (a : Quad) : ℂ :=
  (p0 v a.i : ℂ) * p0 v a.j * p0 v a.k * p0 v a.l

def trace4 (v : State) (F : Quad → ℂ) := ∑ a, pd v a * F a

lemma diag (v : State) (F : Quad → ℂ) :
    ev v (fun a b => hit (a=b) * F a) = trace4 v F := by
  have e (a : Quad) : mon v a a = pd v a := by
    simp only [mon,prod,pd,p0,map_mul,Complex.normSq_eq_conj_mul_self]; ring
  simp only [ev,←mul_assoc,hit_apply,ite_mul_off,Fintype.sum_ite_eq,e,trace4]

lemma tsum_all (v : State) : ∑ a, pd v a = (weight v : ℂ)^4 := by
  unfold pd
  rw [collect (fun i => (p0 v i : ℂ)) (fun i => (p0 v i : ℂ))
    (fun i => (p0 v i : ℂ)) (fun i => (p0 v i : ℂ))]
  simp only [weight,p0,Complex.ofReal_sum];ring

lemma flat_hit (a : Quad) (z : ℂ) : z * hit a.flat =
    if a.i=a.j then if a.j=a.k then if a.k=a.l then z else 0 else 0 else 0 := by
  by_cases h : a.i=a.j <;> by_cases k : a.j=a.k <;> simp [hit,flat,h,k,apply_ite]
  all_goals split <;> simp_all

lemma tsum_four (v : State) :
    trace4 v (fun a => hit a.flat) = pmom v 4 := by
  simp only [trace4,expand,flat_hit,pd,←ite_sum_zero,
    Fintype.sum_ite_eq,pmom,Complex.ofReal_sum,Complex.ofReal_pow]
  exact sum_congr rfl fun _ _ => by ring

lemma tsum_three (v : State) :
    trace4 v (fun a => hit (a.i=a.j ∧ a.j=a.k)) = (pmom v 3 : ℂ) * weight v := by
  simp only [trace4,expand,hit_apply,ite_and,pd,←ite_sum_zero,Fintype.sum_ite_eq,
    pmom,weight,Complex.ofReal_sum,Complex.ofReal_pow,p0,←mul_sum,←sum_mul]
  simp only [mul_assoc,pow_succ,pow_zero,one_mul]

lemma tsum_pair (v : State) :
    trace4 v (fun a => hit (a.i=a.j ∧ a.k=a.l)) = (pmom v 2 : ℂ)^2 := by
  simp only [trace4,expand,hit_apply,ite_and,pd,←ite_sum_zero,
    Fintype.sum_ite_eq,pmom,Complex.ofReal_sum,Complex.ofReal_pow]
  simp only [sq,mul_assoc,←mul_sum]
  rw [sum_mul]
  simp only [mul_assoc]

lemma tsum_xor (v : State) :
    8 * trace4 v (fun a => hit (a.σ=0)) = (fourth v : ℂ) := by
  have e (x : F8) :
      (walsh (p0 v) x : ℂ)^4 = ∑ a, pd v a * c (σ a * x) := by
    let f (i : F8) := (c (x*i) : ℂ) * p0 v i
    have u : (walsh (p0 v) x : ℂ) = ∑ i, f i := by
      simp [f,walsh]
    rw [u,show (∑ i, f i)^4 = (∑ i, f i)*(∑ i, f i)*(∑ i, f i)*(∑ i, f i) by ring,←collect]
    refine sum_congr rfl fun a _ => ?_
    simp only [pd,σ,f,add_mul,c_add,Complex.ofReal_mul,mul_comm x]
    ring
  simp only [fourth,Complex.ofReal_sum,Complex.ofReal_pow,e]
  rw [sum_comm]
  simp only [←mul_sum,sum_char,trace4]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma flat_amplitude (v : State) :
    ∑ a, prod v a * hit a.flat = ∑ i, v i ^ 4 := by
  simp only [expand,prod,flat_hit,←ite_sum_zero,Fintype.sum_ite_eq]
  exact sum_congr rfl fun _ _ => by ring

lemma tsum_coherent (v : State) :
    ev v (fun a b => hit (a.flat ∧ b.flat)) = coherent v := by
  have e (a b : Quad) : hit (a.flat ∧ b.flat) = conj (hit a.flat) * hit b.flat := by
    rw [hit_and];simp [hit]
  simp_rw [e]
  rw [ev_split,flat_amplitude,coherent,Complex.normSq_eq_conj_mul_self]

theorem computational (v : State) :
    evZ v localPart = (momentForm v : ℂ) - 9 * (weight v : ℂ)^4 := by
  have g := tsum_xor v
  have m := tsum_four v
  have n := tsum_three v
  have p := tsum_pair v
  simp only [evZ,localPart,Int.cast_add,Int.cast_mul,Int.cast_sub,cast_tag,Int.cast_neg,
    Int.cast_ofNat,ev_add,tsum_coherent,diag,momentForm,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  simp only [trace4,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,
    mul_left_comm (pd v _) (-(24:ℂ)),mul_left_comm (pd v _) (16:ℂ),
    mul_left_comm (pd v _) (18:ℂ),mul_left_comm (pd v _) (3:ℂ),
    ←mul_sum,tsum_all] at g m n p ⊢
  linear_combination (norm := ring) -24*m + 16*n + 18*p - 3/8*g

end Spread.Eight.Quad
