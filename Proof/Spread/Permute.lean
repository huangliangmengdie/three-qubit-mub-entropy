module

public import Spread.Quad

/-! Symmetrize a four-copy kernel in its two sets of arguments.
Only the adjacent transpositions are needed to justify the averaging. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Quad
open Finset F8

def swap0 (a : Quad) : Quad := ⟨a.j,a.i,a.k,a.l⟩
lemma prod_swap0 (v : State) (a : Quad) : prod v (swap0 a) = prod v a := by
  unfold prod swap0; ring

def swap1 (a : Quad) : Quad := ⟨a.i,a.k,a.j,a.l⟩
lemma prod_swap1 (v : State) (a : Quad) : prod v (swap1 a) = prod v a := by
  unfold prod swap1; ring

def swap2 (a : Quad) : Quad := ⟨a.i,a.j,a.l,a.k⟩
lemma prod_swap2 (v : State) (a : Quad) : prod v (swap2 a) = prod v a := by
  unfold prod swap2; ring

def pm (F : Quad → ℤ) (a : Quad) : ℤ :=
    F ⟨a.i,a.j,a.k,a.l⟩ + F ⟨a.i,a.j,a.l,a.k⟩ + F ⟨a.i,a.k,a.j,a.l⟩ +
    F ⟨a.i,a.k,a.l,a.j⟩ + F ⟨a.i,a.l,a.j,a.k⟩ + F ⟨a.i,a.l,a.k,a.j⟩ +
    F ⟨a.j,a.i,a.k,a.l⟩ + F ⟨a.j,a.i,a.l,a.k⟩ + F ⟨a.j,a.k,a.i,a.l⟩ +
    F ⟨a.j,a.k,a.l,a.i⟩ + F ⟨a.j,a.l,a.i,a.k⟩ + F ⟨a.j,a.l,a.k,a.i⟩ +
    F ⟨a.k,a.i,a.j,a.l⟩ + F ⟨a.k,a.i,a.l,a.j⟩ + F ⟨a.k,a.j,a.i,a.l⟩ +
    F ⟨a.k,a.j,a.l,a.i⟩ + F ⟨a.k,a.l,a.i,a.j⟩ + F ⟨a.k,a.l,a.j,a.i⟩ +
    F ⟨a.l,a.i,a.j,a.k⟩ + F ⟨a.l,a.i,a.k,a.j⟩ + F ⟨a.l,a.j,a.i,a.k⟩ +
    F ⟨a.l,a.j,a.k,a.i⟩ + F ⟨a.l,a.k,a.i,a.j⟩ + F ⟨a.l,a.k,a.j,a.i⟩

def orbit (a : Quad) : List Quad :=
  [⟨a.i,a.j,a.k,a.l⟩, ⟨a.i,a.j,a.l,a.k⟩, ⟨a.i,a.k,a.j,a.l⟩,
   ⟨a.i,a.k,a.l,a.j⟩, ⟨a.i,a.l,a.j,a.k⟩, ⟨a.i,a.l,a.k,a.j⟩,
   ⟨a.j,a.i,a.k,a.l⟩, ⟨a.j,a.i,a.l,a.k⟩, ⟨a.j,a.k,a.i,a.l⟩,
   ⟨a.j,a.k,a.l,a.i⟩, ⟨a.j,a.l,a.i,a.k⟩, ⟨a.j,a.l,a.k,a.i⟩,
   ⟨a.k,a.i,a.j,a.l⟩, ⟨a.k,a.i,a.l,a.j⟩, ⟨a.k,a.j,a.i,a.l⟩,
   ⟨a.k,a.j,a.l,a.i⟩, ⟨a.k,a.l,a.i,a.j⟩, ⟨a.k,a.l,a.j,a.i⟩,
   ⟨a.l,a.i,a.j,a.k⟩, ⟨a.l,a.i,a.k,a.j⟩, ⟨a.l,a.j,a.i,a.k⟩,
   ⟨a.l,a.j,a.k,a.i⟩, ⟨a.l,a.k,a.i,a.j⟩, ⟨a.l,a.k,a.j,a.i⟩]

lemma pm_of_mem (F : Quad → ℤ) {a b : Quad} (h : b ∈ orbit a) : pm F b = pm F a := by
  have t0 (x) : pm F (swap0 x) = pm F x := by
    simp only [pm, swap0]
    ac_rfl
  have t1 (x) : pm F (swap1 x) = pm F x := by
    simp only [pm, swap1]
    ac_rfl
  have t2 (x) : pm F (swap2 x) = pm F x := by
    simp only [pm, swap2]
    ac_rfl
  have u0 : pm F a = pm F a := rfl
  have u1 : pm F ⟨a.j,a.i,a.k,a.l⟩ = pm F a := (t0 ⟨a.i,a.j,a.k,a.l⟩).trans u0
  have u2 : pm F ⟨a.i,a.k,a.j,a.l⟩ = pm F a := (t1 ⟨a.i,a.j,a.k,a.l⟩).trans u0
  have u3 : pm F ⟨a.i,a.j,a.l,a.k⟩ = pm F a := (t2 ⟨a.i,a.j,a.k,a.l⟩).trans u0
  have u4 : pm F ⟨a.j,a.k,a.i,a.l⟩ = pm F a := (t1 ⟨a.j,a.i,a.k,a.l⟩).trans u1
  have u5 : pm F ⟨a.j,a.i,a.l,a.k⟩ = pm F a := (t2 ⟨a.j,a.i,a.k,a.l⟩).trans u1
  have u6 : pm F ⟨a.k,a.i,a.j,a.l⟩ = pm F a := (t0 ⟨a.i,a.k,a.j,a.l⟩).trans u2
  have u7 : pm F ⟨a.i,a.k,a.l,a.j⟩ = pm F a := (t2 ⟨a.i,a.k,a.j,a.l⟩).trans u2
  have u8 : pm F ⟨a.i,a.l,a.j,a.k⟩ = pm F a := (t1 ⟨a.i,a.j,a.l,a.k⟩).trans u3
  have u9 : pm F ⟨a.k,a.j,a.i,a.l⟩ = pm F a := (t0 ⟨a.j,a.k,a.i,a.l⟩).trans u4
  have u10 : pm F ⟨a.j,a.k,a.l,a.i⟩ = pm F a := (t2 ⟨a.j,a.k,a.i,a.l⟩).trans u4
  have u11 : pm F ⟨a.j,a.l,a.i,a.k⟩ = pm F a := (t1 ⟨a.j,a.i,a.l,a.k⟩).trans u5
  have u12 : pm F ⟨a.k,a.i,a.l,a.j⟩ = pm F a := (t2 ⟨a.k,a.i,a.j,a.l⟩).trans u6
  have u13 : pm F ⟨a.i,a.l,a.k,a.j⟩ = pm F a := (t1 ⟨a.i,a.k,a.l,a.j⟩).trans u7
  have u14 : pm F ⟨a.l,a.i,a.j,a.k⟩ = pm F a := (t0 ⟨a.i,a.l,a.j,a.k⟩).trans u8
  have u15 : pm F ⟨a.k,a.j,a.l,a.i⟩ = pm F a := (t2 ⟨a.k,a.j,a.i,a.l⟩).trans u9
  have u16 : pm F ⟨a.j,a.l,a.k,a.i⟩ = pm F a := (t1 ⟨a.j,a.k,a.l,a.i⟩).trans u10
  have u17 : pm F ⟨a.l,a.j,a.i,a.k⟩ = pm F a := (t0 ⟨a.j,a.l,a.i,a.k⟩).trans u11
  have u18 : pm F ⟨a.k,a.l,a.i,a.j⟩ = pm F a := (t1 ⟨a.k,a.i,a.l,a.j⟩).trans u12
  have u19 : pm F ⟨a.l,a.i,a.k,a.j⟩ = pm F a := (t0 ⟨a.i,a.l,a.k,a.j⟩).trans u13
  have u20 : pm F ⟨a.k,a.l,a.j,a.i⟩ = pm F a := (t1 ⟨a.k,a.j,a.l,a.i⟩).trans u15
  have u21 : pm F ⟨a.l,a.j,a.k,a.i⟩ = pm F a := (t0 ⟨a.j,a.l,a.k,a.i⟩).trans u16
  have u22 : pm F ⟨a.l,a.k,a.i,a.j⟩ = pm F a := (t0 ⟨a.k,a.l,a.i,a.j⟩).trans u18
  have u23 : pm F ⟨a.l,a.k,a.j,a.i⟩ = pm F a := (t0 ⟨a.k,a.l,a.j,a.i⟩).trans u20
  simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact u0
  · exact u3
  · exact u2
  · exact u7
  · exact u8
  · exact u13
  · exact u1
  · exact u5
  · exact u4
  · exact u10
  · exact u11
  · exact u16
  · exact u6
  · exact u12
  · exact u9
  · exact u15
  · exact u18
  · exact u20
  · exact u14
  · exact u19
  · exact u17
  · exact u21
  · exact u22
  · exact u23

def evZ (v : State) (F : Quad → Quad → ℤ) := ev v (fun a b => F a b)

lemma reindex (v : State) (f : Quad → ℤ) :
    (∑ a, prod v a * (pm f a : ℂ)) = 24 * ∑ a, prod v a * (f a : ℂ) := by
  have t0 (g : Quad → ℤ) : (∑ a, prod v a * (g (swap0 a) : ℂ)) =
      ∑ a, prod v a * (g a : ℂ) := by
    refine Fintype.sum_equiv (Function.Involutive.toPerm swap0 (by intro a; rfl)) _ _ ?_
    intro a
    change _ = prod v (swap0 a) * (g (swap0 a) : ℂ)
    rw [prod_swap0]
  have t1 (g : Quad → ℤ) : (∑ a, prod v a * (g (swap1 a) : ℂ)) =
      ∑ a, prod v a * (g a : ℂ) := by
    refine Fintype.sum_equiv (Function.Involutive.toPerm swap1 (by intro a; rfl)) _ _ ?_
    intro a
    change _ = prod v (swap1 a) * (g (swap1 a) : ℂ)
    rw [prod_swap1]
  have t2 (g : Quad → ℤ) : (∑ a, prod v a * (g (swap2 a) : ℂ)) =
      ∑ a, prod v a * (g a : ℂ) := by
    refine Fintype.sum_equiv (Function.Involutive.toPerm swap2 (by intro a; rfl)) _ _ ?_
    intro a
    change _ = prod v (swap2 a) * (g (swap2 a) : ℂ)
    rw [prod_swap2]
  have u0 : (∑ a, prod v a * (f a : ℂ)) = ∑ a, prod v a * (f a : ℂ) := rfl
  have u1 : (∑ a, prod v a * (f ⟨a.j,a.i,a.k,a.l⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.i,a.j,a.k,a.l⟩)).trans u0
  have u2 : (∑ a, prod v a * (f ⟨a.i,a.k,a.j,a.l⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t1 (fun a => f ⟨a.i,a.j,a.k,a.l⟩)).trans u0
  have u3 : (∑ a, prod v a * (f ⟨a.i,a.j,a.l,a.k⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t2 (fun a => f ⟨a.i,a.j,a.k,a.l⟩)).trans u0
  have u4 : (∑ a, prod v a * (f ⟨a.j,a.k,a.i,a.l⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.i,a.k,a.j,a.l⟩)).trans u2
  have u5 : (∑ a, prod v a * (f ⟨a.j,a.i,a.l,a.k⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.i,a.j,a.l,a.k⟩)).trans u3
  have u6 : (∑ a, prod v a * (f ⟨a.k,a.i,a.j,a.l⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t1 (fun a => f ⟨a.j,a.i,a.k,a.l⟩)).trans u1
  have u7 : (∑ a, prod v a * (f ⟨a.i,a.k,a.l,a.j⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t1 (fun a => f ⟨a.i,a.j,a.l,a.k⟩)).trans u3
  have u8 : (∑ a, prod v a * (f ⟨a.i,a.l,a.j,a.k⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t2 (fun a => f ⟨a.i,a.k,a.j,a.l⟩)).trans u2
  have u9 : (∑ a, prod v a * (f ⟨a.k,a.j,a.i,a.l⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.k,a.i,a.j,a.l⟩)).trans u6
  have u10 : (∑ a, prod v a * (f ⟨a.j,a.k,a.l,a.i⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.i,a.k,a.l,a.j⟩)).trans u7
  have u11 : (∑ a, prod v a * (f ⟨a.j,a.l,a.i,a.k⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.i,a.l,a.j,a.k⟩)).trans u8
  have u12 : (∑ a, prod v a * (f ⟨a.k,a.i,a.l,a.j⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t1 (fun a => f ⟨a.j,a.i,a.l,a.k⟩)).trans u5
  have u13 : (∑ a, prod v a * (f ⟨a.i,a.l,a.k,a.j⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t1 (fun a => f ⟨a.i,a.l,a.j,a.k⟩)).trans u8
  have u14 : (∑ a, prod v a * (f ⟨a.l,a.i,a.j,a.k⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t2 (fun a => f ⟨a.k,a.i,a.j,a.l⟩)).trans u6
  have u15 : (∑ a, prod v a * (f ⟨a.k,a.j,a.l,a.i⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.k,a.i,a.l,a.j⟩)).trans u12
  have u16 : (∑ a, prod v a * (f ⟨a.j,a.l,a.k,a.i⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.i,a.l,a.k,a.j⟩)).trans u13
  have u17 : (∑ a, prod v a * (f ⟨a.l,a.j,a.i,a.k⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.l,a.i,a.j,a.k⟩)).trans u14
  have u18 : (∑ a, prod v a * (f ⟨a.k,a.l,a.i,a.j⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t1 (fun a => f ⟨a.j,a.l,a.i,a.k⟩)).trans u11
  have u19 : (∑ a, prod v a * (f ⟨a.l,a.i,a.k,a.j⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t1 (fun a => f ⟨a.l,a.i,a.j,a.k⟩)).trans u14
  have u20 : (∑ a, prod v a * (f ⟨a.k,a.l,a.j,a.i⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.k,a.l,a.i,a.j⟩)).trans u18
  have u21 : (∑ a, prod v a * (f ⟨a.l,a.j,a.k,a.i⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.l,a.i,a.k,a.j⟩)).trans u19
  have u22 : (∑ a, prod v a * (f ⟨a.l,a.k,a.i,a.j⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t1 (fun a => f ⟨a.l,a.j,a.i,a.k⟩)).trans u17
  have u23 : (∑ a, prod v a * (f ⟨a.l,a.k,a.j,a.i⟩ : ℂ)) =
      ∑ a, prod v a * (f a : ℂ) :=
    (t0 (fun a => f ⟨a.l,a.k,a.i,a.j⟩)).trans u22
  simp only [pm,Int.cast_add,mul_add,sum_add_distrib,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,u15,u16,u17,u18,u19,u20,u21,u22,u23]
  ring

def avg (F : Quad → Quad → ℤ) (a b : Quad) := pm (fun x => pm (F x) b) a

lemma ev_avg (v : State) (F : Quad → Quad → ℤ) : evZ v (avg F) = 576 * evZ v F := by
  have step (f : Quad → ℤ) :
      (∑ a, starRingEnd ℂ (prod v a) * (pm f a : ℂ)) =
      24 * ∑ a, starRingEnd ℂ (prod v a) * (f a : ℂ) := by
    have h := congrArg (starRingEnd ℂ) (reindex v f)
    rw [map_mul,map_ofNat] at h
    simpa using h
  have e (b : Quad) :
      (∑ a, mon v a b * (avg F a b : ℂ)) =
      24 * ∑ a, mon v a b * (pm (F a) b : ℂ) := by
    simp only [mon,avg,mul_right_comm _ (prod v b),←sum_mul,step]
    ring
  unfold evZ ev
  rw [sum_comm]
  simp_rw [e]
  rw [←mul_sum,sum_comm]
  simp only [mon,mul_assoc,←mul_sum,reindex]
  simp only [mul_left_comm _ (24:ℂ),←mul_sum]
  ring

lemma avg_orbit (F : Quad → Quad → ℤ) {a b x y : Quad}
    (ha : a ∈ orbit x) (hb : b ∈ orbit y) : avg F a b = avg F x y := by
  unfold avg
  rw [pm_of_mem _ ha]
  simp_rw [pm_of_mem _ hb]

end Spread.Eight.Quad
