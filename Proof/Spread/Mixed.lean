module

public import Spread.Density

/-! Quantitative extension to arbitrary density operators. For every
binary finite-field spread the uncertainty exceeds the pure minimum
by at least the linear entropy divided by ln 2. -/
@[expose] public section
noncomputable section
namespace Spread.Density
open Finset Real

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

lemma cross_collision {v w : Vec K} (hv : UnitState v) (hw : UnitState w) :
    ∑ b, ∑ i, prob v b i * prob w b i = 1 + Complex.normSq (pair v w) := by
  have h := pauli_overlap hv hw
  simp only [bias,walsh_dot,←mul_sum] at h
  exact mul_left_cancel₀ (dim_ne K) h

variable {M : DM K} (h : Valid M)

lemma mix_mul (f : Rows K → K → ℝ) :
    ∑ b, ∑ i, distribution M b i * f b i =
      ∑ j, h.w j * ∑ b, ∑ i, prob (h.vec j) b i * f b i := by
  simp only [h.probability,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,
    mul_sum,mul_assoc]
  rw [sum_comm (f:=fun j b => ∑ i, h.w j * (prob (h.vec j) b i * f b i))]
  exact sum_congr rfl fun b _ => sum_comm

include h

theorem collision : ∑ b, ∑ i, (distribution M b i)^2 = 1 + purity M := by
  have g (j : K) :
      ∑ b, ∑ i, prob (h.vec j) b i * distribution M b i = 1 + h.w j := by
    simp_rw [mul_comm (prob (h.vec j) _ _),mix_mul h (prob (h.vec j))]
    simp only [cross_collision (h.norm _) (h.norm j),h.orthogonal,
      apply_ite Complex.normSq,Complex.normSq_one,Complex.normSq_zero,
      mul_add,mul_one,mul_ite,mul_zero,sum_add_distrib,h.sum_w,Fintype.sum_ite_eq']
  simp_rw [sq,mix_mul h (distribution M),g]
  simp only [mul_add,mul_one,←sq,sum_add_distrib,h.sum_w,h.spectral_purity]

lemma score_total :
    ∑ b, Simplex.score (distribution M b) = total M * log 2 + (1 + purity M) := by
  have r (b : Rows K) : Simplex.score (distribution M b) =
      entropy (distribution M b) * log 2 + ∑ i, distribution M b i ^ 2 := by
    simp only [Simplex.score,sum_add_distrib,entropy,div_mul_cancel₀ _ log2_pos.ne',
      negMulLog_def,neg_mul,sum_neg_distrib]
  simp only [r,sum_add_distrib,←sum_mul,total,collision h]

lemma score_lower :
    minimum K * log 2 + 2 ≤ ∑ b, Simplex.score (distribution M b) := by
  have jensen (b : Rows K) :
      ∑ i, h.w i * Simplex.score (prob (h.vec i) b) ≤
        Simplex.score (distribution M b) := by
    rw [h.probability]
    exact Simplex.concave.le_map_sum (fun i _ => h.nonneg i) h.sum_w
      (fun i _ => ⟨prob_nonneg _ _,normalization (h.norm i) b⟩)
  apply le_trans _ (sum_le_sum (fun b _ => jensen b))
  rw [sum_comm]
  simp only [←Finset.mul_sum]
  calc
    minimum K * log 2 + 2 = ∑ i, h.w i * (minimum K * log 2 + 2) := by
      rw [←sum_mul,h.sum_w,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
      have q := score_total (pure_valid (h.norm i))
      simp only [pure_distribution,pure_total,pure_purity (h.norm i)] at q
      rw [q]
      linarith only [mul_le_mul_of_nonneg_right (min_le (h.norm i)) log2_pos.le]

theorem purity_bound : minimum K + (1 - purity M) / log 2 ≤ total M := by
  have a := score_lower h
  rw [score_total h] at a
  rw [←le_sub_iff_add_le',div_le_iff₀ log2_pos]
  linarith only [a]

theorem lower : minimum K ≤ total M :=
  le_trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h.purity_le_one)
    log2_pos.le)) (purity_bound h)

theorem optimal_iff :
    total M = minimum K ↔ ∃ v, UnitState v ∧ M = projector v ∧ uncertainty v = minimum K := by
  constructor
  · intro e
    have p := purity_bound h
    rw [e,add_le_iff_nonpos_right,div_le_iff₀ log2_pos,zero_mul,sub_nonpos] at p
    obtain ⟨v,hv,d⟩ := h.rank_one (le_antisymm h.purity_le_one p)
    exact ⟨v,hv,d,by rw [←pure_total,←d,e]⟩
  · rintro ⟨v,_,rfl,e⟩
    rw [pure_total,e]

omit h in
theorem sharp (K : Type) [Field K] [Fintype K] [DecidableEq K] [System K] :
    IsLeast (total '' {M : DM K | Valid M}) (minimum K) := by
  obtain ⟨v,hv,ev,_⟩ := attained K
  exact ⟨⟨projector v,pure_valid hv,(pure_total _).trans ev⟩,
    by rintro _ ⟨M,hM,rfl⟩;exact lower hM⟩

omit h in
theorem eight_bound {M : DM F8} (h : Valid M) :
    20.182 + (1-purity M)/log 2 < total M :=
  lt_of_lt_of_le (add_lt_add_left Eight.interval.1 _) (purity_bound h)

end Spread.Density
