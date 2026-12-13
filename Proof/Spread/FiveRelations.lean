module

public import Spread.EncodeFive
public import Spread.TotalsFive

/-! Exact packed linear expressions for the target and the Walsh relations. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open Pent F8 Finset
open Pack (Sound sum8 sound8)

def dg (i j k l : F8) : Pack := encode ⟨i,j,k,l,0⟩ ⟨i,j,k,l,0⟩

def dp : Pack :=
  ((sum8 fun i => sum8 fun j => dg i i i j).diff
   (sum8 fun i => sum8 fun j => dg i i j j)).times 4608

def gp : Pack :=
  ((sum8 fun i => sum8 fun j => sum8 fun k => sum8 fun l => dg i j k l).times 128).diff
   ((sum8 fun i => sum8 fun j => sum8 fun k => dg i j k (i+j+k)).times 576)

lemma dg_sound (v : State) (i j k l : F8) :
    Sound (indexValue v) (dg i j k l) (diag v i j k l) := encode_sound v _ _

lemma dp_sound (v : State) : Sound (indexValue v) dp (mass v * D v) := by
  rw [D_value]
  apply (((sound8 fun i => sound8 fun j => dg_sound v i i i j).sub
    (sound8 fun i => sound8 fun j => dg_sound v i i j j)).mul 4608).congr
  norm_num [Dvec]

lemma gp_sound (v : State) : Sound (indexValue v) gp (mass v * G v) := by
  rw [G_value]
  apply (((sound8 fun i => sound8 fun j => sound8 fun k => sound8 fun l =>
    dg_sound v i j k l).mul 128).sub ((sound8 fun i => sound8 fun j => sound8 fun k =>
    dg_sound v i j k (i+j+k)).mul 576)).congr
  norm_num [Gvec]

def sgn (x : F8) : ℤ := if parity x then -1 else 1

lemma cast_sgn (x : F8) : (sgn x : ℝ) = c x := by
  change (sgn x : ℝ) = paritySign (parity x)
  cases h : parity x <;> simp [sgn,h,paritySign]

def last (a : Pent) (i j k l : F8) : Pent :=
  ⟨i,j,k,l,a.σ+(i+j+k+l)⟩

def walshCode (a b : Pent) :=
  sum8 fun i => sum8 fun j => sum8 fun k => sum8 fun l =>
    let t := last a i j k l
    (encode a t).times (sgn (dot b t))

lemma walsh_last (v : State) (a b : Pent) (i j k l : F8) :
    ∑ m, c (dot b ⟨i,j,k,l,m⟩) * moment v a ⟨i,j,k,l,m⟩ =
    c (dot b (last a i j k l)) * moment v a (last a i j k l) := by
  rw [sum_eq_single (a.σ+(i+j+k+l))]
  · rfl
  · intro m _ hm
    have h : moment v a ⟨i,j,k,l,m⟩ = 0 := by
      by_contra g
      have p : a.σ = i+j+k+l+m := (support g).1
      rw [p,add_comm (i+j+k+l) m,add_twice] at hm
      exact hm rfl
    rw [h,mul_zero]
  simp

lemma walsh_sound (v : State) (a b : Pent) :
    Sound (indexValue v) (walshCode a b) (∑ t, c (dot b t) * moment v a t) := by
  rw [Pent.expand]
  simp_rw [walsh_last]
  apply sound8;intro i
  apply sound8;intro j
  apply sound8;intro k
  apply sound8;intro l
  exact ((encode_sound v a (last a i j k l)).mul _).congr (by rw [cast_sgn])

def relation (a b : Pent) := (walshCode a b).diff (walshCode b a)

lemma relation_sound (v : State) (a b : Pent) :
    Sound (indexValue v) (relation a b) 0 :=
  ((walsh_sound v a b).sub (walsh_sound v b a)).congr (sub_eq_zero.mpr (walsh_relation v a b))

end Spread.Eight.Five
