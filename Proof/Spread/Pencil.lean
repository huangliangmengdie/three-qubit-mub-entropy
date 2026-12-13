module

public import Spread.Diagonal

/-! A two-parameter family of 189-square identities. The parameter
pair (1,3) recovers the corrected line inequality. The pair (8,19)
controls the fourth moment. -/
@[expose] public section
noncomputable section
namespace Spread.Eight
open F8 Finset

def squareTerms (s t : ℝ) (M : Block) :=
  (s*M e3 e3 + t*M e1 e5)^2 + (s*M e5 e5 + t*M e1 e7)^2 +
  (s*M e7 e7 + t*M e1 e3)^2

def pencil (v : State) (s t : ℝ) :=
  ∑ b, ∑ k ∈ univ.erase (0:F8), squareTerms s t (tile (chart v b) k)

lemma pencil_all (v : State) (s t : ℝ) :
    pencil v s t = ∑ b, ∑ k, squareTerms s t (tile (chart v b) k) := by
  apply sum_congr rfl
  intro b _
  simp [squareTerms]

theorem pencil_nonneg (v : State) (s t : ℝ) : 0 ≤ pencil v s t := by
  apply sum_nonneg
  intro b _
  apply sum_nonneg
  intro k _
  unfold squareTerms
  positivity

theorem at_one_three (v : State) : pencil v 1 3 = squares189 v := by
  simp [pencil,squares189,squareTerms,three]

lemma pencil_tile (v : State) (k : F8) (s t : ℝ) :
    4 * squareTerms s t (tile v k) -
    (3*s^2+2*s*t-t^2) * diagonal (tile v k) -
    (2*s*t) * folded (tile v k) -
    (t^2-4*s*t) * plain (tile v k) =
    -s^2 * discrepancy (fun a b => tile v k a b ^ 2) +
    2*t^2 * imbalance (fun a b => tile v k a b ^ 2) := by
  rw [plain8 v k,folded8]
  unfold squareTerms discrepancy imbalance expanded diagonal first other
  ring

lemma pencil_row (v : State) (s t : ℝ) :
    4 * (∑ k, squareTerms s t (tile v k)) -
    (3*s^2+2*s*t-t^2) * (∑ k, diagonal (tile v k)) -
    (2*s*t) * (∑ k, folded (tile v k)) -
    (t^2-4*s*t) * (∑ k, plain (tile v k)) = 0 := by
  have h := sum_congr (s₁ := (univ : Finset F8)) rfl (fun k _ => pencil_tile v k s t)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,discrepancy,imbalance] at h
  obtain ⟨a,b⟩ := split_balance v
  unfold discrepancy table at a
  unfold imbalance table at b
  rw [h,a,b];ring

theorem family {v : State} (hv : UnitState v) (s t : ℝ) :
    4 * pencil v s t = (3*s^2+2*s*t-t^2) * diagMass v +
      16*s*t * D v + 8*(t^2-4*s*t) * G v := by
  have d := D_formula hv
  have g := G_formula hv
  rw [dimension] at d g
  have h := sum_congr (s₁ := (univ : Finset (Rows F8))) rfl
    (fun b _ => pencil_row (chart v b) s t)
  simp only [sum_sub_distrib,←mul_sum,sum_const_zero] at h
  rw [pencil_all,diagonal_identity]
  linear_combination (norm := ring) h - (s*t/4)*d - (t^2-4*s*t)/8*g

theorem family_moments {v : State} (hv : UnitState v) (s t : ℝ) :
    4 * pencil v s t = (3*s^2+2*s*t-t^2) *
      (35 * powerSum v 3 - 3 * powerSum v 4 - 960 - 19 * D v + 24 * G v) +
      16*s*t * D v + 8*(t^2-4*s*t) * G v := by
  rw [family hv,quartic_bridge hv]
  ring

theorem squares378 {v : State} (hv : UnitState v) :
    32 * (35 * powerSum v 3 - 3 * powerSum v 4 + 9 * G v - 960) =
    pencil v 8 19 + 7 * pencil v 0 1 := by
  linarith only [family_moments hv 8 19,family_moments hv 0 1]

lemma spread_count : (Fintype.card (Rows F8) : ℝ) = 9 := by
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,show (Fintype.card F8:ℝ) = 8 from dimension]
  norm_num

lemma purity8 {v : State} (hv : UnitState v) :
    ∑ b, second (r v b) = 16 := by
  have h := purity hv
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,spread_count,dimension] at h
  linarith

/-- A sharp bound on the fourth-moment deficit. Equality holds when
all 63 nontrivial Pauli biases have common magnitude one third. -/
theorem sic_identity {v : State} (hv : UnitState v) :
    56/9 - G v = ∑ b, ∑ x ∈ univ.erase (0:F8), ((r v b x)^2 - 1/9)^2 := by
  have p := purity8 hv
  have e (b : Rows F8) : ∑ x ∈ univ.erase (0:F8), ((r v b x)^2 - 1/9)^2 =
      (7/9)*second (r v b) - magic (r v b) - 56/81 := by
    have t := sum_erase_add (s:=(univ : Finset F8))
      (fun x => ((r v b x)^2 - 1/9)^2) (mem_univ 0)
    rw [r_zero,show weight v=1 from hv] at t
    have w (x : F8) : ((r v b x)^2 - 1/9)^2 =
        7/9*(r v b x)^2 - ((r v b x)^2*(1-(r v b x)^2)) + 1/81 := by ring
    conv_rhs at t => simp only [w,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,
      card_univ,nsmul_eq_mul,show (Fintype.card F8:ℝ) = 8 from dimension]
    unfold second magic; linarith
  simp only [e,sum_sub_distrib,←mul_sum,p,G,sum_const,card_univ,nsmul_eq_mul,spread_count]
  norm_num; ring

theorem deficit_upper {v : State} (hv : UnitState v) : G v ≤ 56/9 := by
  rw [←sub_nonneg,sic_identity hv]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem moment_bound {v : State} (hv : UnitState v) :
    904 ≤ 35 * powerSum v 3 - 3 * powerSum v 4 := by
  linarith only [squares378 hv,pencil_nonneg v 8 19,pencil_nonneg v 0 1,deficit_upper hv]

end Spread.Eight
