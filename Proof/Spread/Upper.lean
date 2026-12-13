module

public import Spread.Path

/-! Rigorous entropy comparison on the explicit path. The decimal
bounds are rational numbers. Exponentials are bounded from below
by their finite Taylor sums at nonnegative arguments. -/
@[expose] public section
noncomputable section
namespace Spread.Eight
open Real Finset

def sicNats := 9*log 3 + 26/3*log 2 - 5/6*log 5

lemma log_three_lower : 2*log 2 - 0.2876820725 ≤ log 3 := by
  have h : log (4/3) ≤ 0.2876820725 := by
    rw [log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num [sum_range_succ,Nat.factorial])
      (sum_le_exp_of_nonneg (by norm_num) 10)
  rw [log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow] at h
  norm_num at h;linarith

lemma log_five_upper : log 5 ≤ 2*log 2 + 0.2231435514 := by
  have h : log (5/4) ≤ 0.2231435514 := by
    rw [log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num [sum_range_succ,Nat.factorial])
      (sum_le_exp_of_nonneg (by norm_num) 10)
  rw [log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow] at h
  norm_num at h;linarith

lemma sic_lower : 20.996389 * log 2 < sicNats := by
  unfold sicNats
  linarith only [log_three_lower,log_five_upper,log_two_gt_d9,log_two_lt_d9]

lemma sic_upper : sicNats < 21 * log 2 := by
  have e : (3:ℝ)^54 < 2^74 * 5^5 := by norm_num
  have h := log_lt_log (by positivity) e
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h
  push_cast at h
  unfold sicNats;linarith

namespace Path
open Kind

lemma log6 : log 6 = log 2 + log 3 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

lemma log12 : log 12 = 2*log 2 + log 3 := by
  rw [show (12:ℝ)=2^2*3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
  norm_num

theorem sic_value : uncertainty (vector 0) * log 2 = sicNats := by
  rw [profile]
  norm_num [dist,num,size,loss,sicNats,log_div,log6,log12]
  ring

theorem sic_less_than_21 : uncertainty (vector 0) < 21 := by
  apply lt_of_mul_lt_mul_right _ log2_pos.le
  rw [sic_value]
  exact sic_upper

def scale2 : Kind → ℕ
  | up | down => 2
  | peak | major => 1
  | tiny => 21
  | minor => 3

def upperLog : Kind → ℝ
  | up    => 0.4041342176
  | down  => 0.4081342189
  | peak  => 0.4061332183
  | tiny  => 0.3587001650
  | minor => 0.4061322183
  | major => 0.1813883497

def step : ℝ := 1/1000

lemma positive (k : Kind) : 0 < dist step k := by
  cases k <;> norm_num [step,dist,num,size]

set_option maxHeartbeats 4200000 in
lemma exp_check (k : Kind) :
    (dist step k * 2 ^ scale2 k)⁻¹ ≤ exp (upperLog k) := by
  have h : 0 ≤ upperLog k := by cases k <;> norm_num [upperLog]
  refine le_trans ?_ (sum_le_exp_of_nonneg h 10)
  cases k <;> norm_num [step,dist,num,size,scale2,upperLog,sum_range_succ,Nat.factorial]

def ceiling (k : Kind) :=
    dist step k * (scale2 k * 0.6931471808 + upperLog k)

lemma term_upper (k : Kind) : loss (dist step k) ≤ ceiling k := by
  have hp := positive k
  have hz := (log_le_iff_le_exp (by positivity)).mpr (exp_check k)
  rw [log_inv,log_mul hp.ne' (by positivity),log_pow] at hz
  have up : -log (dist step k) ≤ scale2 k * 0.6931471808 + upperLog k := by
    linarith only [hz,mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (scale2 k))]
  rw [loss,neg_mul,←mul_neg]
  exact mul_le_mul_of_nonneg_left up hp.le

lemma ceiling_sum :
    7*(3*ceiling up + ceiling down + ceiling peak + 3*ceiling tiny) +
      2*(7*ceiling minor + ceiling major) < 20.9962714 * log 2 := by
  refine lt_trans ?_ (mul_lt_mul_of_pos_left log_two_gt_d9 (by norm_num : 0 < (20.9962714:ℝ)))
  norm_num [ceiling,dist,num,step,size,scale2,upperLog]

theorem upper : uncertainty (vector step) < 20.9962714 := by
  apply lt_of_mul_lt_mul_right _ log2_pos.le
  rw [profile]
  linarith only [ceiling_sum,term_upper up,term_upper down,term_upper peak,
    term_upper tiny,term_upper minor,term_upper major]

theorem perturbation : uncertainty (vector step) < uncertainty (vector 0) := by
  apply lt_of_mul_lt_mul_right _ log2_pos.le
  rw [sic_value]
  linarith only [mul_lt_mul_of_pos_right upper log2_pos,sic_lower,log2_pos]

end Path

theorem bounds :
    (∀ v : State, UnitState v → 20.182 < uncertainty v) ∧
    (∃ v : State, UnitState v ∧ uncertainty v < 20.9962714) := by
  refine ⟨fun v hv => ?_,Path.vector Path.step,Path.unit _,Path.upper⟩
  norm_num
  exact lower hv

end Spread.Eight
