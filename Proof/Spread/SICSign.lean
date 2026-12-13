module

public import Spread.SICGrid

/-! An exceptional sign theorem. Although the uncorrected line sum can
be negative on general pure states of three qubits, it is nonnegative
on every Pauli SIC fiducial. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.SIC
open F8 Finset

def lattice (x : ℝ) := x^2=0 ∨ x^2=4/81 ∨ x^2=16/81

lemma small (x : ℝ) (hx : lattice x) (lt : x^2 < 16/81) : x^2 ≤ 4/81 := by
  rcases hx with h|h|h <;> linarith

/-- If the first row has an entry of magnitude 2/9, it has four
entries of this magnitude. A diagonal belonging to another column
then cannot have magnitude 4/9, by symmetry and the row length. -/
lemma cross_bound (x y z w d : ℝ) (hx : lattice x) (hy : lattice y)
    (_hz : lattice z) (hw : lattice w) (hd : lattice d)
    (h : x^2+y^2+z^2+w^2=16/81) (g : z^2+d^2 ≤ 16/81) :
    0 ≤ y^2 + d*y := by
  rcases hy with a|a|a
  · rw [sq_eq_zero_iff.mp a];norm_num
  · have e : x^2 ≤ 4/81 := small x hx (by linarith [sq_nonneg z,sq_nonneg w])
    have f : w^2 ≤ 4/81 := small w hw (by linarith [sq_nonneg x,sq_nonneg z])
    have m := small d hd (by linarith)
    linarith only [sq_nonneg (y+d),a,m]
  linarith only [sq_nonneg (y+d),sq_nonneg z,g,a]

def rest (M : Block) :=
  (M e1 e5^2 + M e3 e3 * M e1 e5) +
  (M e1 e7^2 + M e5 e5 * M e1 e7) +
  (M e1 e3^2 + M e7 e7 * M e1 e3)

lemma rest_nonneg {v : State} (hv : PauliSIC v) (k : F8) : 0 ≤ rest (tile v k) := by
  by_cases hk : k=0
  · simp [hk,rest]
  let M := tile v k
  have g {a b} (ha : active a) (hb : active b) : lattice (M a b) := entries hv hk ha hb
  have a := row_length hv hk live1
  have b := row_length hv hk live3
  have c := row_length hv hk live5
  have d := row_length hv hk live7
  rw [tile_symm v k e3 e1] at b
  rw [tile_symm v k e5 e1] at c
  rw [tile_symm v k e7 e1] at d
  change 0 ≤ rest M
  apply add_nonneg
  · apply add_nonneg
    · exact cross_bound _ _ _ _ _ (g live1 live1) (g live1 live5) (g live1 live3)
        (g live1 live7) (g live3 live3) (by unfold M;linarith only [a])
        (by unfold M;linarith only [b,sq_nonneg (tile v k e3 e5),sq_nonneg (tile v k e3 e7)])
    · exact cross_bound _ _ _ _ _ (g live1 live1) (g live1 live7) (g live1 live5)
        (g live1 live3) (g live5 live5) (by unfold M;linarith only [a])
        (by unfold M;linarith only [c,sq_nonneg (tile v k e5 e3),sq_nonneg (tile v k e5 e7)])
  exact cross_bound _ _ _ _ _ (g live1 live1) (g live1 live3) (g live1 live7)
    (g live1 live5) (g live7 live7) (by unfold M;linarith only [a])
    (by unfold M;linarith only [d,sq_nonneg (tile v k e7 e3),sq_nonneg (tile v k e7 e5)])

lemma rest_identity (v : State) (k : F8) :
    folded (tile v k) - plain (tile v k) =
      4*rest (tile v k) - 2*imbalance (fun i j => tile v k i j ^ 2) := by
  rw [folded8,plain8 v k]
  unfold expanded diagonal first other rest imbalance
  ring

lemma anchor (v : State) :
    ∑ k, (folded (tile v k) - plain (tile v k)) = 4 * ∑ k, rest (tile v k) := by
  have h := (split_balance v).2
  unfold imbalance table at h
  simp only [rest_identity,imbalance,sum_sub_distrib,sum_add_distrib,←mul_sum,h]
  ring

theorem nonneg {v : State} (hv : UnitState v) (hs : PauliSIC v) : 0 ≤ T v := by
  have h := product_fibres hv
  rw [dimension] at h
  simp_rw [anchor] at h
  have g : 0 ≤ ∑ b, 4 * ∑ k, rest (tile (chart v b) k) :=
    sum_nonneg fun b _ => mul_nonneg (by norm_num) (sum_nonneg fun k _ =>
      rest_nonneg (chart_sic hs b) k)
  linarith only [g,h]

end Spread.Eight.SIC
