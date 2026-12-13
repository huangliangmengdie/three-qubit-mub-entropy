module

public import Spread.Routes
public import Spread.Packed

/-! Verified conversion of an arbitrary ordered mixed moment into a
coefficient of one of forty representative moments, or zero.
Bad or missing hints set the failure flag. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open Pent Hints F8

def indexValue (v : State) (n : ℕ) :=
  moment v (representative n).1 (representative n).2

def twist (a : Pent) : ℕ → Pent
  | 0 => a
  | n+1 => (twist a n).map (fun z => z*z)

lemma twist_ok (v : State) (a b : Pent) (n : ℕ) :
    moment v (twist a n) (twist b n) = moment v a b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [twist,twist,Pent.square,ih]

def moved (h : Move) (x : F8) (a : Pent) :=
  twist (a.map (fun z => h.u*(z+x))) h.iterate

lemma moved_ok (v : State) (h : Move) (hh : h.u ≠ 0) (x : F8) (a b : Pent) :
    moment v (moved h x a) (moved h x b) = moment v a b := by
  rw [moved,moved,twist_ok]
  exact (Pent.scale v hh (a.map (·+x)) (b.map (·+x))).trans (Pent.shift v x a b)

def dest (h : Move) : Pent × Pent :=
  if h.exchange then (representative h.idx).swap else representative h.idx

def Valid (h : Move) (a b : Pent) : Prop :=
  h.idx<40 ∧ h.u ≠ 0 ∧
    (moved h a.σ a).ls.Perm (dest h).1.ls ∧ (moved h a.σ b).ls.Perm (dest h).2.ls

instance (h : Move) (a b : Pent) : Decidable (Valid h a b) := by
  unfold Valid; infer_instance

lemma valid_value (v : State) (h : Move) (a b : Pent) (hh : Valid h a b) :
    indexValue v h.idx = moment v a b := by
  rw [←moved_ok v h hh.2.1 a.σ a b,Pent.perm v hh.2.2.1 hh.2.2.2]
  unfold dest indexValue
  split
  · exact Pent.symm _ _ _
  rfl

def encode (a b : Pent) : Pack :=
  if a.σ=b.σ ∧ a.τ=b.τ then
    let h := hint a b
    if Valid h a b then Pack.single h.idx else Pack.none
  else Pack.nil

lemma encode_sound (v : State) (a b : Pent) :
    Pack.Sound (indexValue v) (encode a b) (moment v a b) := by
  unfold encode
  split
  · dsimp only
    split
    next h => exact (Pack.Sound.atom _ h.1).congr (valid_value v _ _ _ h)
    exact Pack.Sound.bad
  next h => exact Pack.Sound.zero.congr (by
    symm;by_contra g;exact h (support g))

end Spread.Eight.Five
