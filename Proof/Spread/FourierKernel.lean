module

public import Spread.SignTensor

/-! A normalized Fourier transform converts the diagonal kernel to
  σ(a)=σ(b) times the integer-valued finite part, divided by 128. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Quad
open F8 Finset
open scoped ComplexConjugate

lemma fourth_power (v : State) (x : F8) :
    64 * (rot v x)^4 = ∑ a, prod v a * (c (σ a*x) : ℂ) := by
  let f (i) := (c (x*i) : ℂ) * v i
  have e : (Real.sqrt (dim F8) : ℂ)^4 = 64 := by
    rw [show 4=2*2 by rfl,pow_mul,←Complex.ofReal_pow,Real.sq_sqrt (dim_pos F8).le,dimension]
    norm_num
  have g : fourier v x = ∑ i, f i := rfl
  rw [rot,div_pow,e,mul_div_cancel₀ _ (by norm_num : (64 : ℂ) ≠ 0),g,
    show (∑ i, f i)^4 = (∑ i, f i)*(∑ i, f i)*(∑ i, f i)*(∑ i, f i) by ring,←collect]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod,σ,f,←sign_row,mul_comm x]
  ring

lemma rot_coherent (v : State) :
    8 * ∑ x, (rot v x)^4 = ∑ a, prod v a * hit (σ a=0) := by
  have h := sum_congr (s₁:=(univ : Finset F8)) rfl fun x _ => fourth_power v x
  rw [←mul_sum,sum_comm] at h
  simp only [←mul_sum,sum_char] at h
  have e (a : Quad) : prod v a * (8 * hit (a.σ = 0)) = 8 * (prod v a * hit (a.σ=0)) := by ring
  simp only [e,←mul_sum] at h
  linear_combination (norm := ring) h/8

lemma valueCoh (v : State) :
    ev v (fun a b => sig a b * hit (σ a=0)) = 64 * (coherent (rot v) : ℂ) := by
  have e (a b : Quad) :
      sig a b * hit (σ a=0) = conj (hit (σ a=0)) * hit (σ b=0) := by
    by_cases h : σ a = 0
    · simp [sig,hit,h,eq_comm]
    simp [sig,hit,h]
  simp_rw [e]
  rw [ev_split,←rot_coherent,coherent,Complex.normSq_eq_conj_mul_self,map_mul,map_ofNat]
  ring

lemma rot_weight (v : State) : weight (rot v) = weight v := by
  apply Complex.ofReal_injective
  rw [←self_pair,←self_pair,rot_iso]

theorem fourier_kernel (v : State) :
    ev v (fun a b => sig a b * (finitePart a b : ℂ)) =
    128 * (momentForm (rot v) : ℂ) := by
  have e (a b : Quad) : sig a b * (finitePart a b : ℂ) =
      2 * (sig a b * hit (σ a=0)) - 6 * sig a b +
      32 * (sig a b * hit (a.l=b.l)) +
      36 * (sig a b * hit (a.i+a.j=b.i+b.j)) -
      48 * (sig a b * hit (flat (delta a b))) := by
    simp only [finitePart,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_ofNat,cast_tag]
    ring
  simp_rw [e]
  simp only [ev_add,ev_sub,ev_mul,valueCoh,value4,value3,value22,valueShift,momentForm,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_pow,rot_weight]
  ring

end Spread.Eight.Quad
