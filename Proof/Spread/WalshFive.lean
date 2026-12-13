module

public import Spread.Pent

/-! Commutation with the fifth tensor power of the unnormalized Walsh
matrix, written as a relation with a single sum of ordered tuples. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five.Pent
open F8 Finset
open scoped ComplexConjugate

def dot (a b : Pent) := a.i*b.i+a.j*b.j+a.k*b.k+a.l*b.l+a.m*b.m

lemma fourier_expand (v : State) (b : Pent) :
    prod (fourier v) b = ∑ t, (c (dot b t):ℂ)*prod v t := by
  let f (x y : F8) := (c (x*y):ℂ)*v y
  have h : ∑ t : Pent, f b.i t.i*f b.j t.j*f b.k t.k*f b.l t.l*f b.m t.m =
      prod (fourier v) b := by
    rw [expand]
    simp only [←mul_sum,←sum_mul];rfl
  rw [←h]
  refine sum_congr rfl fun i _ => ?_
  simp only [prod,dot,f,c_add,Complex.ofReal_mul];ring

lemma twice_transform (v : State) (i : F8) :
    fourier (fourier v) i = dim F8 * v i := by
  let z (j : F8) : ℂ := if i=j then 1 else 0
  have e (u : F8) : fourier z u = c (i*u) := by
    simp [z,fourier,mul_comm u]
  have h := fourier_dot z v
  simp only [e] at h
  simpa only [z,ite_mul,zero_mul,one_mul,Fintype.sum_ite_eq] using! h

lemma fourier_rot (w : State) (i : F8) :
    fourier (rot w) i = (Real.sqrt (dim F8):ℂ) * w i := by
  have e : fourier (rot w) i =
      fourier (fourier w) i / (Real.sqrt (dim F8):ℂ) := by
    simp only [fourier,rot,←mul_div_assoc,←sum_div]
  rw [e,twice_transform,div_eq_iff
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (dim_pos F8)).ne')]
  rw [mul_right_comm,←sq,←Complex.ofReal_pow,Real.sq_sqrt (dim_pos F8).le]

lemma rotate (w : State) (a b : Pent) :
    (conj (prod (rot w) a)*prod (fourier (rot w)) b).re =
    (conj (prod w b)*prod (fourier w) a).re := by
  have e : prod (fourier (rot w)) b = (Real.sqrt (dim F8):ℂ)^5 * prod w b := by
    simp only [prod,fourier_rot];ring
  have f : prod (rot w) a = prod (fourier w) a / (Real.sqrt (dim F8):ℂ)^5 := by
    simp only [prod,rot,div_mul_div_comm];ring
  rw [e,f,map_div₀,map_pow,Complex.conj_ofReal,div_mul_eq_mul_div,mul_left_comm,
    mul_div_cancel_left₀ _ (pow_ne_zero _
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (dim_pos F8)).ne'))]
  rw [←Complex.conj_re (conj (prod w b)*_),map_mul,starRingEnd_self_apply,mul_comm]

def cross (w : State) (a b : Pent) := conj (prod w a)*prod (fourier w) b

lemma cross_sum (w : State) (a b : Pent) :
    cross w a b = ∑ t, (c (dot b t):ℂ) * mon w a t := by
  rw [cross,fourier_expand,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mon,mul_left_comm]

lemma cross_avg (v : State) (a b : Pent) :
    (total v (fun w => cross w a b)).re = ∑ t, c (dot b t) * moment v a t := by
  simp only [cross_sum,total_sum,total_mul,Complex.re_sum,Complex.re_ofReal_mul,
    moment,momentC]

theorem walsh_relation (v : State) (a b : Pent) :
    ∑ t, c (dot b t) * moment v a t = ∑ t, c (dot a t) * moment v b t := by
  rw [←cross_avg,←cross_avg]
  have e (u w : State) (h : r u = r w) : cross u a b = cross w a b := by
    simp only [cross_sum,mon_density a _ u w h]
  rw [←invariant v rotMap (fun w => cross w a b) e]
  simp only [total,Complex.re_sum,cross,rotate]

end Spread.Eight.Five.Pent
