module

public import Spread.FiveGram

/-! A general verifier for the quintic certificate. The list of Walsh
relations may have arbitrary signs. Only the Gram weights must be positive
or zero. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open Pack (Sound)

abbrev Relations := List (ℤ × Pent × Pent)
def weighted : Relations → Pack
  | [] => Pack.nil
  | (t,a,b)::rs => ((relation a b).times t).plus (weighted rs)

theorem weighted_sound (rs : Relations) (v : State) : Sound (indexValue v) (weighted rs) 0 := by
  induction rs with
  | nil => exact Pack.Sound.zero
  | cons item rs ih =>
    rcases item with ⟨t,a,b⟩
    exact (((relation_sound v a b).mul t).add ih).congr (by ring)

def check (N M : ℤ) (n : ℕ) (p : ℕ → Pent) (ws : Weights) (rs : Relations) :=
  (((dp.times N).diff (gp.times M)).diff
     ((gramCode n p ws).plus (weighted rs))).passes

theorem verify {N M : ℤ} {n : ℕ} {p : ℕ → Pent} {ws : Weights} {rs : Relations}
    (h : check N M n p ws rs = true) (v : State) :
    mass v * ((N:ℝ) * D v - (M:ℝ) * G v) = gramVal n p ws v := by
  have a := ((dp_sound v).mul N).sub ((gp_sound v).mul M)
  have b := (gram_sound n p ws v).add (weighted_sound rs v)
  have e := (a.sub b).finish h
  linarith only [e]

theorem consequence {N M : ℤ} {n : ℕ} {p : ℕ → Pent} {ws : Weights} {rs : Relations}
    (h : check N M n p ws rs = true) (hn : 0 < N) (hm : 2500*M=1661*N)
    {v : State} (hv : UnitState v) : 1661 * G v ≤ 2500 * D v := by
  have u := gram_pos n p ws v
  rw [←verify h] at u
  have z := nonneg_of_mul_nonneg_right u (mass_pos hv)
  have e : 2500*(M:ℝ) = 1661*(N:ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by exact_mod_cast hn)
  linarith only [z,congrArg (fun x : ℝ => x*G v) e]

end Spread.Eight.Five
