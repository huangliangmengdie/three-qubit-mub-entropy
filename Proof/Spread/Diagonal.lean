module

public import Spread.FourthMoment

/-! The diagonal entries of the original tiles measure the fourth-power
phase coherence missing from the probability moments. -/
@[expose] public section
noncomputable section
namespace Spread.Eight
open F8 Finset
open scoped ComplexConjugate

def crossIm (v : State) (x i : F8) := ((v i)^2 * conj ((v (i+x))^2)).im

lemma rect_diag (v : State) (k x : F8) :
    rect v k x x = 4 * walsh (crossIm v x) k := by
  rw [rectangle_formula,dimension]
  simp only [Complex.im_ofReal_mul,Complex.im_sum,add_twice,walsh]
  have h (i : F8) :
      (conj (v (i+x))*v i * ((c (k*i):ℂ) * (v i * conj (v (i+x))))).im =
      c (k*i) * crossIm v x i := by
    rw [crossIm,←Complex.im_ofReal_mul,map_pow]
    congr 1; ring
  simp_rw [h];ring

def diagTotal (v : State) := ∑ k, ∑ a, tile v k a a ^ 2

lemma diag_parseval (v : State) :
    diagTotal v = 128 * ∑ x, ∑ i, crossIm v x i ^ 2 := by
  have e (k) : ∑ a, tile v k a a ^ 2 = ∑ x, rect v k x x ^ 2 := by
    by_cases h : k=0
    · simp only [h,tile_zero]
      have f (x : F8) : rect v 0 x x = 0 := rect_support v (by simp) _
      simp only [f]
    rw [←scale h (fun a => tile v k a a ^ 2)]
    simp only [tile,mul_div_cancel_left₀ _ h]
  unfold diagTotal
  simp_rw [e]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h := walsh_dot (crossIm v x) (crossIm v x)
  simp only [←sq,dimension] at h
  simp only [rect_diag,mul_pow,←mul_sum,h]
  ring

lemma im_square (w : ℂ) : 2 * w.im^2 = Complex.normSq w - (w^2).re := by
  rw [Complex.normSq_apply,sq w,Complex.mul_re]
  ring

lemma cross_square (v : State) (x i : F8) :
    2 * crossIm v x i ^ 2 = p0 v i ^ 2 * p0 v (i+x) ^ 2 -
      (v i ^ 4 * conj (v (i+x)^4)).re := by
  unfold crossIm p0
  rw [im_square]
  simp only [map_mul,map_pow,Complex.normSq_conj,mul_pow,←pow_mul,show 2*2=4 by rfl]

lemma cross_sum (v : State) :
    2 * (∑ x, ∑ i, crossIm v x i ^ 2) = (pmom v 2)^2 - coherent v := by
  rw [sum_comm]
  have h (i : F8) :
      ∑ x, 2 * crossIm v x i ^ 2 =
      ∑ j, (p0 v i ^ 2 * p0 v j ^ 2 - (v i ^ 4 * conj (v j^4)).re) := by
    simp_rw [cross_square,mul_comm (v i^4),add_comm i]
    exact shift i (fun j => p0 v i ^ 2 * p0 v j ^ 2 - (conj (v j^4) * v i^4).re)
  simp only [mul_sum,h]
  simp only [sum_sub_distrib,←mul_sum,←sum_mul,
    ←Complex.re_sum,←map_sum,pmom,coherent,sq]
  rw [Complex.mul_conj,Complex.ofReal_re]

lemma diagTotal_eq (v : State) :
    diagTotal v = 64 * ((pmom v 2)^2 - coherent v) := by
  rw [diag_parseval,←cross_sum]
  ring

lemma diag_part (v : State) (k : F8) :
    ∑ a, tile v k a a ^ 2 = diagonal (tile v k) := by
  apply trim
  intro i hi
  rw [tile_vanish v hi];norm_num

theorem diagonal_identity (v : State) :
    diagMass v = ∑ b, ∑ k, diagonal (tile (chart v b) k) := by
  refine sum_congr rfl fun b _ => ?_
  have h := diagTotal_eq (chart v b)
  simp only [diagTotal,diag_part,pmom,p0_chart] at h
  rw [h,second_prob,dimension]
  ring

end Spread.Eight
