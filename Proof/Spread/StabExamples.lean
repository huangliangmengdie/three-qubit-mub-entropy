module

public import Spread.Stabilizer
public import Spread.Upper

/-! Explicit attainment of the stabilizer minimum. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Stab
open F8 Exact Finset

def word : Word :=
  eight (1,0) (1,0) (0,0) (0,0) (0,0) (0,0) (0,0) (0,0)

def example21 : State := state word 2

theorem normalized : UnitState example21 := by
  refine state_unit word (by norm_num) ?_
  rw [show raw word none 0 = 2 by decide +kernel]; norm_num

theorem stabilizer : Stabilizer example21 := by
  have a : ∀ b x, raw word b x = 0 ∨ raw word b x = 2 := by decide +kernel
  intro b x
  rw [example21,state_r word (by norm_num)]
  rcases a b x with h|h <;> norm_num [h]

theorem achieves21 : uncertainty example21 = 21 := by
  have g : ∀ x, raw word none x = eight 2 0 2 0 2 0 2 0 x := by decide +kernel
  have e : second (r example21 none) = 4 := by
    simp only [second,sum_all,example21,state_r word (by norm_num : (0:ℝ) ≤ 2),g,eight]
    norm_num
  have h := row_cost normalized stabilizer none
  rw [classify normalized stabilizer (show 2 < second (r example21 none) by rw [e];norm_num)]
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> linarith

theorem sharp :
    (∀ v : State, UnitState v → Stabilizer v → 21 ≤ uncertainty v) ∧
    (∃ v : State, UnitState v ∧ Stabilizer v ∧ uncertainty v = 21) :=
  ⟨fun _ v s => lower v s,example21,normalized,stabilizer,achieves21⟩

theorem beats_all {v : State} (hv : UnitState v) (hs : Stabilizer v) :
    uncertainty (Path.vector Path.step) < uncertainty v := by
  linarith only [Path.upper,lower hv hs]

end Spread.Eight.Stab
