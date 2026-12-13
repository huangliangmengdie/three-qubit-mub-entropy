module

public import Spread.SICProfile

/-! Exact minimum within the set of Pauli SIC fiducials. The explicit
perturbation has strictly smaller entropy than every such fiducial. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.SIC
open F8 Finset Real

def low := log 3 + 2/3 * log 2
def high := log 3 + 2 * log 2 - 5/12 * log 5

lemma high_gt_low : low < high := by
  have h := log_lt_log (by norm_num : (0:ℝ)<5^5) (by norm_num : (5:ℝ)^5<2^16)
  rw [log_pow,log_pow] at h
  push_cast at h
  unfold high low;linarith

variable {v : State} (hv : UnitState v) (hs : PauliSIC v)
include hv hs

lemma row_class (b : Rows F8) :
    (correction (r v b) = -4/27 ∧ entropy (prob v b) * log 2 = low) ∨
    (correction (r v b) = 14/27 ∧ entropy (prob v b) * log 2 = high) := by
  obtain ⟨s,g,_⟩ := row_data hv hs b
  have e : entropy (prob v b) * log 2 = ∑ i, Path.loss (prob v b i) := by
    rw [entropy,div_mul_cancel₀ _ log2_pos.ne'];rfl
  rw [correction,variance,third_prob,dimension,s,g,e]
  rcases profiles hv hs b with a|a
  · left
    rw [a Path.loss,a (fun p => p^3)]
    norm_num [low,Path.loss,log_div,Path.log6]
    ring
  right
  rw [a Path.loss,a (fun p => p^3)]
  norm_num [high,Path.loss,log_div,Path.log12]
  ring

open Classical in
def highRows (v : State) := univ.filter fun b => correction (r v b) = 14/27

theorem count : (highRows v).card ≥ 2 := by
  classical
  have e (b) : 27 * correction (r v b) =
      (if correction (r v b) = 14/27 then 18 else 0) - 4 := by
    rcases row_class hv hs b with ⟨g,_⟩|⟨g,_⟩ <;> rw [g] <;> norm_num
  have h := sum_congr (s₁:=(univ : Finset (Rows F8))) rfl (fun b _ => e b)
  simp only [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,
    ←mul_sum,card_univ,spread_count] at h
  have n := nonneg hv hs
  unfold T at n
  have m : 2 ≤ ((highRows v).card:ℝ) := by
    unfold highRows;linarith only [h,n]
  exact_mod_cast m

theorem entropy_identity :
    uncertainty v * log 2 = sicNats + 3/2*(high-low)*T v := by
  have e (b) : entropy (prob v b) * log 2 =
      (7*low+2*high)/9 + 3/2*(high-low)*correction (r v b) := by
    rcases row_class hv hs b with ⟨g,h⟩|⟨g,h⟩ <;> rw [h,g] <;> ring
  rw [uncertainty,sum_mul]
  simp only [e,sum_add_distrib,sum_const,card_univ,spread_count,nsmul_eq_mul,
    ←mul_sum,T,low,high,sicNats]
  ring

theorem optimal : uncertainty (Path.vector 0) ≤ uncertainty v := by
  apply le_of_mul_le_mul_right _ log2_pos
  rw [Path.sic_value,entropy_identity hv hs]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr high_gt_low.le)) (nonneg hv hs))

theorem equality_iff : uncertainty v = uncertainty (Path.vector 0) ↔ T v = 0 := by
  rw [←mul_left_inj' log2_pos.ne',entropy_identity hv hs,Path.sic_value]
  have h : 0 < (3/2:ℝ)*(high-low) := mul_pos (by norm_num) (sub_pos.mpr high_gt_low)
  rw [add_eq_left,mul_eq_zero,or_iff_right h.ne']

theorem beats_all : uncertainty (Path.vector Path.step) < uncertainty v :=
  lt_of_lt_of_le Path.perturbation (optimal hv hs)

omit hv hs in
theorem sharp :
    (∀ v : State, UnitState v → PauliSIC v → sicNats ≤ uncertainty v * log 2) ∧
    (∃ v : State, UnitState v ∧ PauliSIC v ∧ uncertainty v * log 2 = sicNats) := by
  refine ⟨fun u hu su => ?_,Path.vector 0,Path.unit 0,Path.sic,Path.sic_value⟩
  rw [←Path.sic_value]
  exact mul_le_mul_of_nonneg_right (optimal hu su) log2_pos.le

end Spread.Eight.SIC
