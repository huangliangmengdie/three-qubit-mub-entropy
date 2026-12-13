module

public import Spread.Computational

/-! Fourier transform of the four diagonal counting conditions. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Quad
open F8 Finset
open scoped ComplexConjugate

lemma pair_char (a b : F8) : ∑ x, (c (a*x) : ℂ)*c (b*x) = 8*hit (a=b) := by
  rw [c_pairC,dimension]
  by_cases h : a = b <;> norm_num [hit,h]

lemma sign_row (x i j k l : F8) :
    (c (i*x):ℂ)*c (j*x)*c (k*x)*c (l*x) = c ((i+j+k+l)*x) := by
  simp only [add_mul,c_add,Complex.ofReal_mul]

lemma four_signs (a b : Quad) :
    ∑ x, tensor (signK x) (signK x) (signK x) (signK x) a b = 8 * hit (a.σ=b.σ) := by
  rw [←pair_char]
  exact sum_congr rfl fun x _ => by
    simp only [tensor,signK,σ,←sign_row];ring

lemma three_signs (a b : Quad) :
    ∑ x, tensor (signK x) (signK x) (signK x) identityK a b =
    8 * (hit (a.σ=b.σ) * hit (a.l=b.l)) := by
  have e (x) : tensor (signK x) (signK x) (signK x) identityK a b =
      tensor (signK x) (signK x) (signK x) (signK x) a b * hit (a.l=b.l) := by
    by_cases h : a.l=b.l
    · simp [tensor,signK,identityK,h,hit,←Complex.ofReal_mul]
    simp [tensor,identityK,hit,h]
  simp_rw [e,←sum_mul,four_signs,mul_assoc]

lemma two_signs (a b : Quad) :
    ∑ x, ∑ y, tensor (signK x) (signK x) (signK y) (signK y) a b =
    64 * (hit (a.σ=b.σ) * hit (a.i+a.j=b.i+b.j)) := by
  have h : a.σ=b.σ ∧ a.i+a.j=b.i+b.j ↔
      a.i+a.j=b.i+b.j ∧ a.k+a.l=b.k+b.l := by
    unfold σ;rw [add_assoc (_+_),add_assoc (b.i+b.j)]
    by_cases e : a.i+a.j=b.i+b.j <;> simp [e]
  rw [←hit_and,hit_congr h,hit_and]
  have e (x y) : tensor (signK x) (signK x) (signK y) (signK y) a b =
      ((c ((a.i+a.j)*x):ℂ)*c ((b.i+b.j)*x)) *
      ((c ((a.k+a.l)*y):ℂ)*c ((b.k+b.l)*y)) := by
    simp only [tensor,signK,add_mul,c_add,Complex.ofReal_mul]
    ring
  simp_rw [e,←mul_sum,pair_char,←sum_mul,pair_char]
  ring

lemma flat_diff (a b : Quad) (h : flat (delta a b)) : a.σ = b.σ := by
  have e : σ (delta a b) = a.σ + b.σ := by unfold σ delta;ring
  rw [←add_iff,←e]
  obtain ⟨i,j,k⟩ := h
  simp only [σ,i,j,k,twice,zero_add]

lemma shift_sum (a b : Quad) :
    ∑ x, tensor (shiftK x) (shiftK x) (shiftK x) (shiftK x) a b =
    hit (a.σ=b.σ) * hit (flat (delta a b)) := by
  let u := delta a b
  have e : (∑ x, hit (u.i=x)*hit (u.j=x)*hit (u.k=x)*hit (u.l=x)) =
      hit u.flat := by
    conv_lhs =>
      arg 2; ext x
      rw [mul_comm (hit (u.i=x)),mul_right_comm _ (hit (u.i=x)),
          mul_right_comm _ (hit (u.i=x)),hit_apply]
    rw [Fintype.sum_ite_eq,← hit_and,←hit_and]
    apply hit_congr
    unfold flat
    constructor
    · rintro ⟨⟨h,j⟩,k⟩
      exact ⟨h.symm,h.trans j.symm,j.trans k.symm⟩
    rintro ⟨h,j,k⟩
    exact ⟨⟨h.symm,(h.trans j).symm⟩,(h.trans (j.trans k)).symm⟩
  change (∑ x, hit (u.i=x)*hit (u.j=x)*hit (u.k=x)*hit (u.l=x)) = _
  rw [e,←hit_and]
  exact hit_congr ⟨fun g => ⟨flat_diff a b g,g⟩,fun g => g.2⟩

def sig (a b : Quad) := hit (a.σ=b.σ)

lemma value4 (v : State) :
    ev v sig = 512 * (pmom (rot v) 4 : ℂ) := by
  have h := sum_congr (s₁:= (univ : Finset F8)) rfl
    (fun x _ => eval_tensor v (signK x) (signK x) (signK x) (signK x))
  rw [←ev_sum] at h
  simp only [four_signs,ev_mul,eval_sign] at h
  have e (x : F8) : (8*(p0 (rot v) x:ℂ)) * (8*p0 (rot v) x) *
      (8*p0 (rot v) x)*(8*p0 (rot v) x) = 4096*(p0 (rot v) x : ℂ)^4 := by ring
  simp only [e,←mul_sum] at h
  unfold sig
  simp only [pmom,Complex.ofReal_sum,Complex.ofReal_pow]
  linear_combination (norm := ring) h/8

lemma value3 (v : State) :
    ev v (fun a b => sig a b * hit (a.l=b.l)) =
    64 * (pmom (rot v) 3 : ℂ) * weight v := by
  have h := sum_congr (s₁:= (univ : Finset F8)) rfl
    (fun x _ => eval_tensor v (signK x) (signK x) (signK x) identityK)
  rw [←ev_sum] at h
  simp only [three_signs,ev_mul,eval_sign,eval_identity,←sum_mul] at h
  have e (x : F8) : (8*(p0 (rot v) x:ℂ)) * (8*p0 (rot v) x) *
      (8*p0 (rot v) x) = 512*(p0 (rot v) x : ℂ)^3 := by ring
  simp only [e,←mul_sum] at h
  unfold sig
  simp only [pmom,Complex.ofReal_sum,Complex.ofReal_pow]
  linear_combination (norm := ring) h/8

lemma value22 (v : State) :
    ev v (fun a b => sig a b * hit (a.i+a.j=b.i+b.j)) =
    64 * (pmom (rot v) 2 : ℂ)^2 := by
  have h := sum_congr (s₁:= (univ : Finset F8)) rfl (fun x _ =>
    sum_congr (s₁:= (univ : Finset F8)) rfl (fun y _ =>
      eval_tensor v (signK x) (signK x) (signK y) (signK y)))
  simp_rw [←ev_sum] at h
  have e (x y : F8) : (8*(p0 (rot v) x:ℂ)) * (8*p0 (rot v) x) *
      (8*p0 (rot v) y)*(8*p0 (rot v) y) =
      4096*(p0 (rot v) x : ℂ)^2 * (p0 (rot v) y : ℂ)^2 := by ring
  simp only [two_signs,ev_mul,eval_sign,e,←mul_sum,←sum_mul] at h
  unfold sig
  simp only [pmom,Complex.ofReal_sum,Complex.ofReal_pow]
  linear_combination (norm := ring) h/64

lemma valueShift (v : State) :
    ev v (fun a b => sig a b * hit (flat (delta a b))) =
    (fourth (rot v) : ℂ) := by
  have h := sum_congr (s₁:= (univ : Finset F8)) rfl
    (fun x _ => eval_tensor v (shiftK x) (shiftK x) (shiftK x) (shiftK x))
  rw [←ev_sum] at h
  simpa only [sig,shift_sum,eval_shift,fourth,Complex.ofReal_sum,Complex.ofReal_mul,
    pow_succ,pow_zero,one_mul] using h

end Spread.Eight.Quad
