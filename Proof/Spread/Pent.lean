module

public import Spread.Relabel

/-! Fifth mixed moments and their elementary symmetries. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8 Finset
open scoped ComplexConjugate

structure Pent where
  i : F8
  j : F8
  k : F8
  l : F8
  m : F8
  deriving DecidableEq,Repr

namespace Pent
def equiv : Pent ≃ Quad × F8 where
  toFun a := (⟨a.i,a.j,a.k,a.l⟩,a.m)
  invFun p := ⟨p.1.i,p.1.j,p.1.k,p.1.l,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Pent := Fintype.ofEquiv _ equiv.symm

lemma expand {A : Type} [AddCommMonoid A] (f : Pent → A) :
    ∑ a, f a = ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, f ⟨i,j,k,l,m⟩ := by
  rw [←Equiv.sum_comp equiv.symm]
  simp only [Fintype.sum_prod_type,Quad.expand];rfl

def ls (a : Pent) := [a.i,a.j,a.k,a.l,a.m]
def map (g : F8 → F8) (a : Pent) := Pent.mk (g a.i) (g a.j) (g a.k) (g a.l) (g a.m)
def head (a : Pent) : Quad := ⟨a.i,a.j,a.k,a.l⟩
def σ (a : Pent) := a.head.σ+a.m
def τ (a : Pent) := a.head.τ+a.head.σ*a.m
def prod (v : State) (a : Pent) := v a.i * v a.j * v a.k * v a.l * v a.m
def mon (v : State) (a b : Pent) := conj (prod v a) * prod v b
def momentC (v : State) (a b : Pent) := total v (fun w => mon w a b)
def moment (v : State) (a b : Pent) := (momentC v a b).re

lemma mon_density (a b : Pent) (u w : State) (h : r u = r w) :
    mon u a b = mon w a b := by
  have e (v : State) : mon v a b =
      (conj (v a.i)*v b.i) * (conj (v a.j)*v b.j) * (conj (v a.k)*v b.k) *
      (conj (v a.l)*v b.l) * (conj (v a.m)*v b.m) := by
    simp only [mon,prod,map_mul];ring
  simp only [e,density h]

lemma inv (v : State) {U : State → State} (m : MapRows U) (a b : Pent) :
    total v (fun w => mon (U w) a b) = momentC v a b :=
  invariant v m (fun w => mon w a b) (mon_density a b)

lemma symm (v : State) (a b : Pent) : moment v a b = moment v b a := by
  have h (w : State) : (mon w a b).re = (mon w b a).re := by
    rw [←Complex.conj_re (mon w b a),mon,mon,map_mul,starRingEnd_self_apply,mul_comm]
  simp only [moment,momentC,total,Complex.re_sum,h]

lemma perm (v : State) {a b c d : Pent} (p : a.ls.Perm c.ls) (q : b.ls.Perm d.ls) :
    moment v a b = moment v c d := by
  have e (w : State) {s t : Pent} (r : s.ls.Perm t.ls) : prod w s = prod w t := by
    simpa only [ls,prod,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,mul_assoc] using (r.map w).prod_eq
  simp only [moment,momentC,total,mon,e _ p,e _ q]

lemma shift (v : State) (x : F8) (a b : Pent) :
    moment v (a.map (·+x)) (b.map (·+x)) = moment v a b :=
  congrArg Complex.re (inv v (translation x) a b)
lemma scale (v : State) {u : F8} (hu : u ≠ 0) (a b : Pent) :
    moment v (a.map (u*·)) (b.map (u*·)) = moment v a b :=
  congrArg Complex.re (inv v (dilatation hu) a b)
lemma square (v : State) (a b : Pent) :
    moment v (a.map (fun t => t*t)) (b.map (fun t => t*t)) = moment v a b :=
  congrArg Complex.re (inv v frobenius a b)

def factor (t : F8) (a : Pent) := q t (σ a) * c (τ a*t)
lemma prod_shear (w : State) (t : F8) (a : Pent) :
    prod (shear t w) a = factor t a * prod w a := by
  change Quad.prod (shear t w) a.head * shear t w a.m =
      factor t a * (Quad.prod w a.head * w a.m)
  rw [Quad.prod_shear,show shear t w a.m = q t a.m * w a.m from rfl,
    factor,σ,τ,q_add,add_mul,c_add,Complex.ofReal_mul,
    show a.head.σ*a.m*t=t*a.head.σ*a.m by ring]
  have h := c_sq (t*a.head.σ*a.m)
  have z : (c (t*a.head.σ*a.m):ℂ)^2 = 1 := by exact_mod_cast h
  linear_combination (norm := ring)
    -(q t a.head.σ*q t a.m*(c (a.head.τ*t):ℂ)*a.head.prod w*w a.m)*z

lemma phase_one {v : State} {a b : Pent} (h : moment v a b ≠ 0) (t : F8) :
    factor t a = factor t b := by
  have h0 : momentC v a b ≠ 0 := fun p => h (by rw [moment,p];rfl)
  have e := inv v (shearMap t) a b
  have k (w : State) : mon (shear t w) a b =
      (conj (factor t a) * factor t b) * mon w a b := by
    simp only [mon,prod_shear,map_mul];ring
  simp only [k,total_mul] at e
  change conj (factor t a) * factor t b * momentC v a b = momentC v a b at e
  have g := mul_right_cancel₀ h0 (e.trans (one_mul _).symm)
  have u : factor t a * conj (factor t a) = 1 := by
    simp only [factor,map_mul,Complex.conj_ofReal]
    rw [mul_mul_mul_comm,q_conj,←Complex.ofReal_mul,c_mul];simp
  rw [←mul_one (factor t a),←g,←mul_assoc,u,one_mul]

lemma support {v : State} {a b : Pent} (h : moment v a b ≠ 0) :
    σ a = σ b ∧ τ a = τ b := by
  have ext (u w : F8) (e : ∀ t, c (u*t) = c (w*t)) : u = w := by
    have p := c_pair u w
    simp only [e,c_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at p
    by_contra ne
    rw [ite_eq_right ne] at p
    exact dim_ne F8 p
  have e := phase_one h
  have s : σ a = σ b := by
    have d : σ a * σ a = σ b * σ b := by
      apply ext
      intro t
      have p := congrArg (fun z : ℂ => z^2) (e t)
      simp only [factor,mul_pow,q_sq,←Complex.ofReal_pow,c_sq,Complex.ofReal_one,mul_one] at p
      rw [mul_comm _ t,mul_comm (σ b * σ b) t,←mul_assoc,←mul_assoc]
      exact Complex.ofReal_injective p
    exact sqr.injective d
  refine ⟨s,ext _ _ fun t => ?_⟩
  have p := e t
  rw [factor,factor,s] at p
  have n : q t (σ b) ≠ 0 := by
    intro h0
    have g := q_norm t (σ b)
    rw [h0,map_zero] at g
    exact zero_ne_one g
  exact Complex.ofReal_injective (mul_left_cancel₀ n p)

end Pent
end Spread.Eight.Five
