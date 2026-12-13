module

public import Spread.SICMin
public import Spread.StabExamples
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Attainment of the uncertainty minimum and exclusion of both
extremes of the Pauli fourth-moment deficit. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset Set

variable {K : Type} [Field K] [Fintype K] [System K] [DecidableEq K]

omit [Field K] [System K] [DecidableEq K] in
lemma compact_states : IsCompact {v : Vec K | UnitState v} := by
  have hc : IsClosed {v : Vec K | UnitState v} := by
    apply isClosed_eq _ continuous_const
    exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)
  apply (isCompact_closedBall (0 : Vec K) 1).of_isClosed_subset hc
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have a : Complex.normSq (v i) ≤ weight v :=
    single_le_sum (f := fun j => Complex.normSq (v j))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)
  rw [show weight v=1 from hv,Complex.normSq_eq_norm_sq] at a
  exact le_of_sq_le_sq (by simpa using a : ‖v i‖^2 ≤ (1:ℝ)^2) zero_le_one

lemma continuous_probability (b : Rows K) (i : K) : Continuous (fun v => prob v b i) := by
  apply Complex.continuous_normSq.comp
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

lemma continuous_uncertainty : Continuous (uncertainty (K:=K)) := by
  refine continuous_finsetSum _ fun b _ => Continuous.div_const ?_ _
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [neg_mul]
  exact (Real.continuous_mul_log.comp (continuous_probability b i)).neg

def minimum (K : Type) [Field K] [Fintype K] [System K] [DecidableEq K] :=
    sInf (uncertainty '' {v : Vec K | UnitState v})

theorem attained (K : Type) [Field K] [Fintype K] [System K] [DecidableEq K] :
    ∃ v : Vec K, UnitState v ∧ uncertainty v = minimum K ∧
    ∀ w : Vec K, UnitState w → uncertainty v ≤ uncertainty w := by
  have ne : {v : Vec K | UnitState v}.Nonempty := ⟨ket none 0,ket_unit _ _⟩
  obtain ⟨v,hv,h⟩ := compact_states.exists_isMinOn ne continuous_uncertainty.continuousOn
  refine ⟨v,hv,?_,fun w hw => h hw⟩
  symm
  exact IsLeast.csInf_eq ⟨⟨v,hv,rfl⟩,by rintro _ ⟨w,hw,rfl⟩;exact h hw⟩

lemma min_le {v : Vec K} (hv : UnitState v) : minimum K ≤ uncertainty v := by
  obtain ⟨u,_,e,h⟩ := attained K
  rw [←e]
  exact h v hv

theorem deficit_min_iff {v : Vec K} (hv : UnitState v) : G v = 0 ↔ Stabilizer v := by
  have h (b x) : 0 ≤ r v b x^2 * (1-r v b x^2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (r_le hv _ _))
  constructor
  · intro g b x
    have e := (sum_eq_zero_iff_of_nonneg (fun b _ =>
      sum_nonneg fun x _ => h b x)).mp g b (mem_univ _)
    have f := (sum_eq_zero_iff_of_nonneg (fun x _ => h b x)).mp e x (mem_univ _)
    exact (mul_eq_zero.mp f).imp_right (fun z => (sub_eq_zero.mp z).symm)
  intro hs
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro x _
  rcases hs b x with g|g <;> simp [g]

lemma deficit_nonneg {v : Vec K} (hv : UnitState v) : 0 ≤ G v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (r_le hv _ _))

namespace Eight

theorem deficit_max_iff {v : State} (hv : UnitState v) : G v = 56/9 ↔ PauliSIC v := by
  rw [←sub_eq_zero,show G v-56/9 = -(56/9 - G v) by ring,neg_eq_zero,sic_identity hv]
  constructor
  · intro h b x hx
    have e := (sum_eq_zero_iff_of_nonneg (fun b _ => sum_nonneg
      fun i _ => sq_nonneg (r v b i^2 - 1/9))).mp h b (mem_univ _)
    have g := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (r v b i^2 - 1/9)).mp e x
      (mem_erase.mpr ⟨hx,mem_univ _⟩)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp g)
  intro hs
  exact sum_eq_zero fun b _ => sum_eq_zero fun i hi => by
    rw [hs b i (mem_erase.mp hi).1];norm_num

theorem interval : 20.182 < minimum F8 ∧ minimum F8 < 20.9962714 := by
  obtain ⟨v,hv,e,_⟩ := attained F8
  exact ⟨e ▸ bounds.1 v hv,lt_of_le_of_lt (min_le (Path.unit _)) Path.upper⟩

theorem interior_magic {v : State} (hv : UnitState v) (h : uncertainty v = minimum F8) :
    0 < G v ∧ G v < 56/9 := by
  have e : uncertainty v ≤ uncertainty (Path.vector Path.step) :=
    h.trans_le (min_le (Path.unit _))
  exact ⟨(deficit_nonneg hv).lt_of_ne (fun g =>
      (Stab.beats_all hv ((deficit_min_iff hv).mp g.symm)).not_ge e),
    (deficit_upper hv).lt_of_ne (fun g =>
      (SIC.beats_all hv ((deficit_max_iff hv).mp g)).not_ge e)⟩

end Eight
end Spread
