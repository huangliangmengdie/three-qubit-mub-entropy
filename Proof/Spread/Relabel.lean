module

public import Spread.OrbitFive

/-! The computational index transformations preserving the standard rows. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8 Finset

def relabel (g : Equiv.Perm F8) (u : State) (i : F8) := u (g i)

def relabelMap (g : Equiv.Perm F8) (p : Equiv.Perm (Rows F8))
    (l : Rows F8 → Equiv.Perm F8)
    (hd : ∀ a x i, g (i+disp (p a) (l a x)) = g i+disp a x)
    (hf : ∀ a x i, c (freq a x * g i) =
      c (freq a x * g 0) * c (freq (p a) (l a x) * i)) :
    MapRows (relabel g) where
  row := p
  label := l
  iso := by
    intro v w
    exact Equiv.sum_comp g (fun i => star (v i) * w i)
  action := by
    intro a x
    have e := hd a x 0
    rw [zero_add] at e
    have h := hf a x (disp (p a) (l a x))
    rw [e,mul_add,c_add] at h
    replace h := mul_left_cancel₀ (show c (freq a x * g 0) ≠ 0 by
      intro h0;have t:=c_sq (freq a x * g 0);rw [h0] at t;norm_num at t) h
    obtain ⟨s,hs,r⟩ := sign_phase (a:=phase (p a) (l a x))
      (b:=phase a x * c (freq a x * g 0)) (by
        rw [phase_sq,mul_pow,phase_sq,←Complex.ofReal_pow,c_sq,Complex.ofReal_one,mul_one,h])
    refine ⟨s,hs,fun v i => ?_⟩
    simp only [op,relabel,r,hd]
    rw [hf a x i,Complex.ofReal_mul]
    ring

def translation (t : F8) : MapRows (relabel (Equiv.addRight t)) :=
  relabelMap _ (Equiv.refl _) (fun _ => Equiv.refl _) (by
    intro a x i
    change i + disp a x + t = i + t + disp a x;ring) (by
    intro a x i
    change c (freq a x*(i+t)) = c (freq a x*(0+t)) * c (freq a x*i)
    rw [zero_add,mul_add,c_add,mul_comm])

def dilatation {u : F8} (hu : u ≠ 0) : MapRows (relabel (Equiv.mulLeft₀ u hu)) :=
  relabelMap _ (Equiv.optionCongr (Equiv.mulLeft₀ (u*u) (mul_ne_zero hu hu)))
    (fun b => match b with
      | none => Equiv.mulLeft₀ u hu
      | some _ => Equiv.mulLeft₀ u⁻¹ (inv_ne_zero hu)) (by
    rintro (_|a) x i
    · change u*(i+0)=u*i+0
      simp
    change u*(i+u⁻¹*x)=u*i+x
    rw [mul_add,←mul_assoc,mul_inv_cancel₀ hu,one_mul]) (by
    rintro (_|a) x i
    · change c (x*(u*i)) = c (x*(u*0))*c (u*x*i)
      rw [show x*(u*i) = u*x*i by ring,mul_zero,mul_zero,c_zero,one_mul]
    change c (a*x*(u*i)) = c (a*x*(u*0))*c (u*u*a*(u⁻¹*x)*i)
    rw [show u*u*a*(u⁻¹*x)*i=a*x*(u*i) by field_simp,mul_zero,mul_zero,c_zero,one_mul])

def sqr : Equiv.Perm F8 where
  toFun x := x*x
  invFun x := x*x*(x*x)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def frobenius : MapRows (relabel sqr) :=
  relabelMap _ (Equiv.optionCongr sqr.symm) (fun _ => sqr.symm)
    (by decide +kernel) (by
      intro a x i
      rw [show sqr 0 = 0 by rfl,mul_zero,c_zero,one_mul]
      have h : ∀ a x i, parity (freq a x * sqr i) =
          parity (freq (Equiv.optionCongr sqr.symm a) (sqr.symm x) * i) := by
        decide +kernel
      exact congrArg paritySign (h a x i))

end Spread.Eight.Five
