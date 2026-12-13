module

public import Spread.Walsh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A scalar inequality on the entire positive half-line. The two
rational contact points are approximate. The sign proof is exact. -/
@[expose] public section
noncomputable section
namespace Spread.Minorant
open Real Set Finset

def a : ℝ := 1527/1000
def c : ℝ := 1861/500
def b : ℝ := 70/9 - a - c

def A : ℝ := 10424615/10000000
def B : ℝ := -(1/a+1/b+1/c)
def C : ℝ := 1/(9*a*b*c)

lemma C_pos : 0 < C := by norm_num [C,b,a,c]
lemma ha : 0 < a := by norm_num [a]
lemma hab : a < b := by norm_num [a,b,c]
lemma hb : 0 < b := ha.trans hab
lemma hbc : b < c := by norm_num [b,c,a]
lemma hc : 0 < c := hb.trans hbc

def gap (z : ℝ) := log z + (A + B*z + C*(35*z^2 - 3*z^3))
def rate (z : ℝ) := (a-z)*(b-z)*(c-z)/(a*b*c*z)

lemma log_a : log a ≤ 4233051/10000000 := by
  rw [log_le_iff_le_exp ha]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [a,sum_range_succ,Nat.factorial]

lemma log_c : log c ≤ 1314262/1000000 := by
  rw [log_le_iff_le_exp hc]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 11)
  norm_num [c,sum_range_succ,Nat.factorial]

lemma max_a : gap a ≤ 0 := by
  unfold gap
  have h : A+B*a+C*(35*a^2-3*a^3) ≤ -(4233051/10000000) := by
    norm_num [A,B,C,a,b,c]
  linarith only [log_a,h]

lemma max_c : gap c ≤ 0 := by
  unfold gap
  have h : A+B*c+C*(35*c^2-3*c^3) ≤ -(1314262/1000000) := by
    norm_num [A,B,C,a,b,c]
  linarith only [log_c,h]

lemma derivative {z : ℝ} (hz : 0 < z) : HasDerivAt gap (rate z) z := by
  have id := hasDerivAt_id' z
  have h := (Real.hasDerivAt_log hz.ne').add
    (((id.const_mul B).const_add A).add
      ((((id.pow 2).const_mul 35).sub ((id.pow 3).const_mul 3)).const_mul C))
  unfold gap
  convert h using 1
  unfold rate B C b a c
  norm_num
  field_simp
  ring

lemma step {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    ∃ z ∈ Ioo x y, gap y - gap x = rate z * (y-x) := by
  have cont : ContinuousOn gap (Icc x y) := fun z hz =>
    (derivative (hx.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope gap rate hy cont
    (fun _ h => derivative (hx.trans h.1))
  exact ⟨z,hz,((eq_div_iff (sub_pos.mpr hy).ne').mp e).symm⟩

lemma den {z : ℝ} (hz : 0 < z) : 0 ≤ a*b*c*z :=
  (mul_pos (mul_pos (mul_pos ha hb) hc) hz).le

theorem gap_nonpos {z : ℝ} (hz : 0 < z) : gap z ≤ 0 := by
  rcases lt_trichotomy z a with h|h|h
  · obtain ⟨w,⟨hw,hw'⟩,e⟩ := step hz h
    have t : 0 ≤ rate w := div_nonneg (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hw'.le) (sub_nonneg.mpr (hw'.trans hab).le))
      (sub_nonneg.mpr ((hw'.trans hab).trans hbc).le)) (den (hz.trans hw))
    exact le_trans (sub_nonneg.mp (e.symm ▸ mul_nonneg t (sub_nonneg.mpr h.le))) max_a
  · rw [h];exact max_a
  by_cases g : z ≤ b
  · obtain ⟨w,⟨hw,hw'⟩,e⟩ := step ha h
    have t : rate w ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hw.le) (sub_nonneg.mpr (hw'.le.trans g)))
        (sub_nonneg.mpr ((hw'.le.trans g).trans hbc.le))) (den (ha.trans hw))
    linarith only [e,mul_nonpos_of_nonpos_of_nonneg t (sub_nonneg.mpr h.le),max_a]
  have h0 := lt_of_not_ge g
  rcases lt_trichotomy z c with j|j|j
  · obtain ⟨w,⟨hw,hw'⟩,e⟩ := step hz j
    have t : 0 ≤ rate w := div_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (h.trans hw).le) (sub_nonpos.mpr (h0.trans hw).le))
        (sub_nonneg.mpr hw'.le)) (den (hz.trans hw))
    linarith only [e,mul_nonneg t (sub_nonneg.mpr j.le),max_c]
  · rw [j];exact max_c
  obtain ⟨w,⟨hw,_⟩,e⟩ := step hc j
  have t : rate w ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((hab.trans hbc).trans hw).le) (sub_nonpos.mpr (hbc.trans hw).le))
      (sub_nonpos.mpr hw.le)) (den (hc.trans hw))
  linarith only [e,mul_nonpos_of_nonpos_of_nonneg t (sub_nonneg.mpr j.le),max_c]

/-- Entropy of an individual outcome measured in natural units.
The extension at zero is automatically zero on both sides. -/
theorem probability {p : ℝ} (hp : 0 ≤ p) :
    (3*log 2 + A)*p + (8*B)*p^2 +
      C * (35*64*p^3 - 3*512*p^4) ≤ -p * log p := by
  rcases hp.eq_or_lt with h|h
  · simp [←h]
  have g := gap_nonpos (z:=8*p) (by positivity)
  rw [gap,Real.log_mul (by norm_num) h.ne',show (8:ℝ)=2^3 by norm_num,Real.log_pow] at g
  norm_num only [Nat.cast_ofNat] at g
  linarith only [mul_nonpos_of_nonneg_of_nonpos h.le g]

lemma arithmetic :
    (10091/500 : ℝ) * log 2 <
      (3*log 2 + A)*9 + 8*B*2 + C*(13574/15) := by
  have h : 0 < (27-10091/500)*(0.6931471803:ℝ) + A*9 + 8*B*2 + C*(13574/15) := by
    norm_num [A,B,C,b,a,c]
  linarith only [h,log_two_gt_d9]

end Spread.Minorant
