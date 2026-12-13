module

public import Spread.Quad
public import Mathlib.Tactic.LinearCombination

/-! Fourth-order invariants of a row, and the tensor product arithmetic
used to evaluate the kernel. All sums are finite. -/
@[expose] public section
noncomputable section
namespace Spread.Eight
open F8 Finset
open scoped ComplexConjugate

def p0 (v : State) (i : F8) := Complex.normSq (v i)
def pmom (v : State) (n : ℕ) := ∑ i, p0 v i ^ n
def fourth (v : State) := ∑ x, (walsh (p0 v) x)^4
def coherent (v : State) := Complex.normSq (∑ i, v i ^ 4)
def momentForm (v : State) :=
    coherent v - 24 * pmom v 4 + 16 * pmom v 3 * weight v +
    18 * (pmom v 2)^2 - 3/8 * fourth v

lemma chart_weight (v : State) (b : Rows F8) : weight (chart v b) = weight v := by
  apply Complex.ofReal_injective
  rw [←self_pair,←self_pair,chart_iso]

lemma p0_chart (v : State) (b : Rows F8) (i : F8) :
    p0 (chart v b) i = prob v b i := (prob_chart _ _ _).symm

lemma fourth_chart (v : State) (b : Rows F8) :
    fourth (chart v b) = ∑ x, (r v b x)^4 := by
  simp only [fourth,walsh,p0_chart,bias]

namespace Quad

abbrev Kr := F8 → F8 → ℂ

def eval1 (v : State) (A : Kr) :=
  ∑ i, ∑ j, conj (v i) * v j * A i j

def tensor (A B C E : Kr) (a b : Quad) :=
  A a.i b.i * B a.j b.j * C a.k b.k * E a.l b.l

lemma collect (f g h k : State) :
    ∑ a : Quad, f a.i * g a.j * h a.k * k a.l =
    (∑ i, f i)*(∑ j, g j)*(∑ l, h l)*(∑ r, k r) := by
  rw [expand]
  simp only [←mul_sum,←sum_mul]

lemma eval_tensor (v : State) (A B C E : Kr) :
    ev v (tensor A B C E) = eval1 v A * eval1 v B * eval1 v C * eval1 v E := by
  let f (X : Kr) i j := conj (v i) * v j * X i j
  have h (a b : Quad) : mon v a b * tensor A B C E a b =
      f A a.i b.i * f B a.j b.j * f C a.k b.k * f E a.l b.l := by
    simp only [f,mon,prod,tensor,map_mul]; ring
  unfold ev
  simp_rw [h]
  simp_rw [collect]
  exact collect (fun i => ∑ j, f A i j) (fun i => ∑ j, f B i j)
    (fun i => ∑ j, f C i j) (fun i => ∑ j, f E i j)

def identityK (i j : F8) := hit (i=j)
def signK (x i j : F8) := (c (i*x) : ℂ) * c (j*x)
def shiftK (x i j : F8) := hit (i+j=x)

lemma eval_identity (v : State) : eval1 v identityK = weight v := by
  simp only [eval1,identityK,hit_apply,Fintype.sum_ite_eq,weight,
      Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

lemma eval_sign (v : State) (x : F8) : eval1 v (signK x) = 8 * (p0 (rot v) x : ℂ) := by
  have h : (p0 (rot v) x : ℂ) =
      (conj (fourier v x) * fourier v x) / 8 := by
    rw [p0,Complex.normSq_eq_conj_mul_self,rot,map_div₀,Complex.conj_ofReal,
      div_mul_div_comm,←sq,←Complex.ofReal_pow,Real.sq_sqrt (dim_pos F8).le,dimension]
    norm_num
  rw [h,mul_div_cancel₀ _ (by norm_num : (8:ℂ) ≠ 0)]
  simp only [eval1,signK,fourier,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm i x,mul_comm j x];ring

lemma eval_shift (v : State) (x : F8) :
    eval1 v (shiftK x) = walsh (p0 (rot v)) x := by
  have h : shear 0 v = v := by
    have h0 (i : F8) : q 0 i = 1 := by cases i <;> rfl
    funext i; rw [shear,h0,one_mul]
  have e (i : F8) : op (some 0) x v i = v (i+x) := by
    have h0 : q 0 x = 1 := by cases x <;> rfl
    simp [finite_row,h0]
  have u : p0 (rot v) = prob v (some 0) := by
    funext i;rw [←p0_chart,chart,h]
  rw [u,←bias,←expect]
  have q (i j : F8) : i+j=x ↔ j=i+x := by
    constructor
    · intro z; rw [←z,add_twice']
    rintro rfl;rw [add_twice']
  simp only [eval1,shiftK,hit_apply,q,Fintype.sum_ite_eq',pair,e]

lemma ev_split (v : State) (f g : Quad → ℂ) :
    ev v (fun a b => conj (f a) * g b) =
    conj (∑ a, prod v a * f a) * (∑ a, prod v a * g a) := by
  simp only [ev,mon,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Quad
end Spread.Eight
