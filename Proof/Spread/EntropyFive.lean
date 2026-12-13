module

public import Spread.LogFive
public import Spread.EntropyMoment
public import Spread.Mixed

/-! The five-copy entropy bound for all pure and mixed input states. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8 Finset MinorantFive

lemma one {v : State} (hv : UnitState v) (b : Rows F8) (i : F8) : prob v b i ≤ 1 := by
  conv_rhs => rw [←normalization hv b]
  exact single_le_sum (f:=prob v b) (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)

theorem logarithmic {v : State} (hv : UnitState v) :
    (3*Real.log 2+A)*9 + 8*B*2 +
      (31817357 * powerSum v 3 - 5263746 * powerSum v 4 + 312759 * powerSum v 5)/L ≤
      uncertainty v * Real.log 2 := by
  have e : uncertainty v * Real.log 2 =
      ∑ b, ∑ i, -(prob v b i)*Real.log (prob v b i) := by
    simp only [uncertainty,entropy,←sum_div,div_mul_cancel₀ _ log2_pos.ne']
  rw [e]
  have h := sum_le_sum (s := (univ : Finset (Rows F8))) fun b _ =>
    sum_le_sum (s := (univ : Finset F8)) fun i _ =>
      probability (p:=prob v b i) (Complex.normSq_nonneg _) (one hv b i)
  simp only [sum_add_distrib,sum_sub_distrib,←sum_div,←mul_sum,prob_mass hv,collisions hv] at h
  unfold powerSum L at *
  norm_num only [Nat.reduceSub]
  linarith only [h]

theorem lower {v : State} (hv : UnitState v) : 20.6799 < uncertainty v := by
  apply lt_of_mul_lt_mul_right _ log2_pos.le
  have h := div_le_div_of_nonneg_right (OrderFive.inequality hv) (show 0 ≤ L by norm_num [L])
  linarith only [h,logarithmic hv,arithmetic]

theorem interval : 20.6799 < minimum F8 ∧ minimum F8 < 20.9962714 := by
  obtain ⟨v,hv,e,_⟩ := attained F8
  exact ⟨e ▸ lower hv,Eight.interval.2⟩

theorem mixed {M : Density.DM F8} (h : Density.Valid M) :
    20.6799 + (1-Density.purity M)/Real.log 2 < Density.total M :=
  lt_of_lt_of_le (add_lt_add_left interval.1 _) (Density.purity_bound h)

end Spread.Eight.Five
