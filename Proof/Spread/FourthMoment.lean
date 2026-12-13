module

public import Spread.FourierKernel
public import Spread.Kernel

/-! The exceptional moment relation for the standard nine bases in
dimension eight. Shearing supplies the second label of the kernel. -/
@[expose] public section
noncomputable section
namespace Spread.Eight
open F8 Finset
open scoped ComplexConjugate

namespace Quad

lemma prod_shear (v : State) (t : F8) (a : Quad) :
    prod (shear t v) a = q t (σ a) * c (τ a*t) * prod v a := by
  have e : q t (σ a) = (q t a.i*q t a.j*q t a.k*q t a.l) * c (τ a*t) := by
    unfold σ τ
    rw [q_add,q_add,q_add,add_mul,add_mul,c_add,c_add,
      show a.i*a.j*t=t*a.i*a.j by ring,show (a.i+a.j)*a.k*t=t*(a.i+a.j)*a.k by ring,
      show (a.i+a.j+a.k)*a.l*t=t*(a.i+a.j+a.k)*a.l by ring]
    simp only [Complex.ofReal_mul];ring
  rw [e,mul_assoc _ (c (τ a*t):ℂ) (c (τ a*t):ℂ),←Complex.ofReal_mul,c_mul,Complex.ofReal_one,mul_one]
  unfold prod shear
  ring

lemma mon_shear (v : State) (t : F8) (a b : Quad) (h : a.σ=b.σ) :
    mon (shear t v) a b =
      mon v a b * ((c (τ a*t):ℂ) * c (τ b*t)) := by
  simp only [mon,prod_shear,map_mul,Complex.conj_ofReal,h]
  conv_rhs =>
    rw [←one_mul (conj _ * _ * _),←conj_q t (σ b)]
  ring

lemma shear_sum (v : State) (a b : Quad) :
    ∑ t, mon (shear t v) a b * (sig a b * (finitePart a b:ℂ)) =
      8 * (mon v a b * (hit (block a b) * (finitePart a b:ℂ))) := by
  by_cases h : a.σ=b.σ
  · simp_rw [mon_shear v _ a b h,←sum_mul,←mul_sum,pair_char]
    have m : hit (block a b) = hit (a.τ=b.τ) := by
      apply hit_congr; simp [block,h]
    rw [m]
    simp only [sig,hit,h,ite_true]
    ring
  have g : ¬block a b := fun e => h e.1
  simp [sig,hit,h,g]

lemma finite_eval (v : State) :
    ev v (fun a b => hit (block a b) * (finitePart a b:ℂ)) =
      16 * ∑ t, (momentForm (chart v (some t)) : ℂ) := by
  have h := sum_congr (s₁ := (univ : Finset F8)) rfl fun t _ => fourier_kernel (shear t v)
  unfold ev at h
  rw [sum_comm] at h
  have e (a : Quad) :
      (∑ t, ∑ b, mon (shear t v) a b * (sig a b * (finitePart a b:ℂ))) =
      8 * ∑ b, mon v a b * (hit (block a b) * (finitePart a b:ℂ)) := by
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun b _ => shear_sum v a b
  simp only [e,←mul_sum] at h
  simp only [ev,chart]
  linear_combination (norm := ring) h/8

end Quad

/-- A four-copy identity. This version is homogeneous and holds without
normalizing the input vector. -/
theorem moment_identity (v : State) :
    ∑ b, momentForm (chart v b) = 9 * (weight v)^4 := by
  have h := Quad.evaluate_zero v
  have u := Quad.computational v
  unfold Quad.evZ at u
  simp only [Quad.evZ,Quad.rawKernel,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
    Quad.cast_tag,Quad.ev_add,Quad.ev_mul,u,Quad.finite_eval] at h
  apply Complex.ofReal_injective
  rw [Fintype.sum_option,Complex.ofReal_add,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
  change (momentForm v:ℂ) + _ = _
  linear_combination (norm := ring) h/16

def powerSum (v : State) (m : ℕ) :=
  (8:ℝ)^(m-1) * ∑ b, ∑ i, (prob v b i)^m

def diagMass (v : State) :=
  ∑ b, (second (r v b)^2 - 64 * coherent (chart v b))

lemma powerSum_eq (v : State) (m : ℕ) :
    powerSum v m = 8^(m-1) * ∑ b, pmom (chart v b) m := by
  simp only [powerSum,pmom,p0_chart]

lemma third_sum (v : State) : ∑ b, third (r v b) = powerSum v 3 := by
  simp only [powerSum,third_prob,dimension,←mul_sum,show (3:ℕ)-1=2 by rfl]

lemma g_sum {v : State} (hv : UnitState v) :
    G v = 16 - ∑ b, fourth (chart v b) := by
  have e (b : Rows F8) : magic (r v b) = second (r v b) - fourth (chart v b) := by
    rw [fourth_chart,magic,second,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h := purity hv
  simp only [second,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_option,Nat.cast_add,Nat.cast_one,mul_one] at h
  rw [show (Fintype.card F8 : ℝ) = 8 from dimension,dimension] at h
  simp only [G,e,sum_sub_distrib,second]
  linarith

/-- The relation used for the degree-four entropy minorant. -/
theorem quartic_bridge {v : State} (hv : UnitState v) :
    35 * powerSum v 3 - 3 * powerSum v 4 =
      960 + diagMass v + 19 * D v - 24 * G v := by
  have s (b : Rows F8) : second (r v b) = 8 * pmom (chart v b) 2 := by
    simp only [second_prob,dimension,pmom,p0_chart]
  have d : D v = powerSum v 3 - ∑ b, second (r v b)^2 := by
    simp only [D,variance,sum_sub_distrib,third_sum]
  have h := moment_identity v
  simp only [momentForm,chart_weight,show weight v=1 from hv,mul_one,one_pow,
    sum_add_distrib,sum_sub_distrib,←mul_sum] at h
  rw [d,g_sum hv,powerSum_eq,powerSum_eq]
  simp only [diagMass,s,mul_pow,sum_sub_distrib,←mul_sum,
    show (3:ℕ)-1=2 by rfl,show (4:ℕ)-1=3 by rfl]
  linarith only [h]

end Spread.Eight
