module

public import Spread.Entropy

/-! A degree-five probability minorant on the closed interval [0,1].
The four roots of the derivative of the comparison function are rational.
Both interior maxima and the right endpoint are checked explicitly. -/
@[expose] public section
noncomputable section
namespace Spread.MinorantFive
open Real Finset Set

def a : ℝ := 112/93
def b : ℝ := 73/38
def c : ℝ := 167/59
def d : ℝ := 20/3
def A : ℝ := 1.35848384
def B : ℝ := -12658539/6826960
def L : ℝ := 54615680
def f (z : ℝ) := A + B*z + (31817357*z^2 - 5263746*z^3 + 312759*z^4)/L
def g (z : ℝ) := log z + f z
def rate (z : ℝ) := (a-z)*(b-z)*(c-z)*(d-z)/(a*b*c*d*z)

lemma ha : 0 < a := by norm_num [a]
lemma hab : a < b := by norm_num [a,b]
lemma hbc : b < c := by norm_num [b,c]
lemma hcd : c < d := by norm_num [c,d]
lemma hd8 : d < 8 := by norm_num [d]
lemma hb : 0 < b := ha.trans hab
lemma hc : 0 < c := hb.trans hbc
lemma hd : 0 < d := hc.trans hcd

lemma max_a : g a ≤ 0 := by
  have h : log a ≤ 0.185899379 := by
    rw [log_le_iff_le_exp ha]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [a,sum_range_succ,Nat.factorial]
  have e : f a ≤ -0.185899379 := by norm_num [f,A,B,L,a]
  rw [g];linarith only [h,e]

lemma max_c : g c ≤ 0 := by
  have h : log c ≤ 1.040456369 := by
    rw [log_le_iff_le_exp hc]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 14)
    norm_num [c,sum_range_succ,Nat.factorial]
  have e : f c ≤ -1.040456369 := by norm_num [f,A,B,L,c]
  rw [g];linarith only [h,e]

lemma max_eight : g 8 ≤ 0 := by
  have h : log 8 ≤ 2.08 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have e : f 8 ≤ -2.08 := by norm_num [f,A,B,L]
  rw [g];linarith only [h,e]

lemma derivative {z : ℝ} (hz : 0 < z) : HasDerivAt g (rate z) z := by
  have id := hasDerivAt_id' z
  have u := (Real.hasDerivAt_log hz.ne').add
    (((id.const_mul B).const_add A).add
      (((((id.pow 2).const_mul 31817357).sub ((id.pow 3).const_mul 5263746)).add
        ((id.pow 4).const_mul 312759)).div_const L))
  unfold g f
  convert u using 1
  unfold rate a b c d B L
  norm_num
  field_simp
  ring

lemma step {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    ∃ z ∈ Ioo x y, g y - g x = rate z * (y-x) := by
  have cont : ContinuousOn g (Icc x y) := fun z hz =>
    (derivative (hx.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope g rate hy cont
    (fun _ h => derivative (hx.trans h.1))
  exact ⟨z,hz,((eq_div_iff (sub_pos.mpr hy).ne').mp e).symm⟩

lemma den {z : ℝ} (hz : 0 < z) : 0 ≤ a*b*c*d*z :=
  (mul_pos (mul_pos (mul_pos (mul_pos ha hb) hc) hd) hz).le

theorem comparison {z : ℝ} (hz : 0 < z) (h8 : z ≤ 8) : g z ≤ 0 := by
  rcases lt_trichotomy z a with h|h|h
  · obtain ⟨w,⟨hw,hw'⟩,e⟩ := step hz h
    have t : 0 ≤ rate w := div_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hw'.le) (sub_nonneg.mpr (hw'.trans hab).le))
      (sub_nonneg.mpr ((hw'.trans hab).trans hbc).le))
      (sub_nonneg.mpr (((hw'.trans hab).trans hbc).trans hcd).le)) (den (hz.trans hw))
    linarith only [e,mul_nonneg t (sub_nonneg.mpr h.le),max_a]
  · rw [h];exact max_a
  by_cases j : z ≤ b
  · obtain ⟨w,⟨hw,hw'⟩,e⟩ := step ha h
    have t : rate w ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hw.le) (sub_nonneg.mpr (hw'.le.trans j)))
        (sub_nonneg.mpr ((hw'.le.trans j).trans hbc.le)))
        (sub_nonneg.mpr (((hw'.le.trans j).trans hbc.le).trans hcd.le))) (den (ha.trans hw))
    linarith only [e,mul_nonpos_of_nonpos_of_nonneg t (sub_nonneg.mpr h.le),max_a]
  have h0 := lt_of_not_ge j
  rcases lt_trichotomy z c with l|l|l
  · obtain ⟨w,⟨hw,hw'⟩,e⟩ := step hz l
    have t : 0 ≤ rate w := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (h.trans hw).le) (sub_nonpos.mpr (h0.trans hw).le))
        (sub_nonneg.mpr hw'.le)) (sub_nonneg.mpr (hw'.trans hcd).le)) (den (hz.trans hw))
    linarith only [e,mul_nonneg t (sub_nonneg.mpr l.le),max_c]
  · rw [l];exact max_c
  by_cases k : z ≤ d
  · obtain ⟨w,⟨hw,hw'⟩,e⟩ := step hc l
    have t : rate w ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr ((hab.trans hbc).trans hw).le)
          (sub_nonpos.mpr (hbc.trans hw).le))
        (sub_nonpos.mpr hw.le)) (sub_nonneg.mpr (hw'.le.trans k))) (den (hc.trans hw))
    linarith only [e,mul_nonpos_of_nonpos_of_nonneg t (sub_nonneg.mpr l.le),max_c]
  have d0 := lt_of_not_ge k
  rcases h8.eq_or_lt with r|r
  · rw [r];exact max_eight
  obtain ⟨w,⟨hw,_⟩,e⟩ := step hz r
  have t : 0 ≤ rate w := div_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (h.trans hw).le) (sub_nonpos.mpr (h0.trans hw).le))
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (l.trans hw).le)
        (sub_nonpos.mpr (d0.trans hw).le))) (den (hz.trans hw)) |>.trans_eq (by
          unfold rate;ring)
  linarith only [e,mul_nonneg t (sub_nonneg.mpr r.le),max_eight]

theorem probability {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) :
    (3*log 2 + A)*p + (8*B)*p^2 +
      (31817357*64*p^3 - 5263746*512*p^4 + 312759*4096*p^5)/L ≤ -p * log p := by
  rcases hp.eq_or_lt with t|t
  · simp [←t]
  have u := comparison (z:=8*p) (by positivity) (by linarith)
  rw [g,f,Real.log_mul (by norm_num) t.ne',show (8:ℝ)=2^3 by norm_num,Real.log_pow] at u
  norm_num only [Nat.cast_ofNat] at u
  unfold L at *
  linarith only [mul_nonpos_of_nonneg_of_nonpos t.le u]

theorem arithmetic :
    20.6799 * log 2 < (3*log 2+A)*9 + 8*B*2 + 713284239/L := by
  have e : 0 < (27-20.6799)*(0.6931471803:ℝ) + A*9 + 8*B*2 + 713284239/L := by
    norm_num [A,B,L]
  linarith only [e,log_two_gt_d9]

end Spread.MinorantFive
