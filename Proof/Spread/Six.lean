module

public import Spread.Commutation
public import Spread.F8

/-! A small obstruction in the binary symplectic space. No six finite
rows of the order-eight spread meet a common commuting clique. The
search is performed only on slopes 2,3,4,5,6,7. The two omitted slopes
can always be moved to 0 and 1. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Six
open F8 Finset

def ok (a b x y : F8) : Prop := parity ((a+b)*x*y) = false
instance (a b x y : F8) : Decidable (ok a b x y) := by unfold ok;infer_instance

lemma ok_iff (a b x y : F8) :
    ok a b x y ↔ commSign (some a) x (some b) y = 1 := by
  unfold commSign
  simp only [disp,freq,show a*x*y+b*y*x=(a+b)*x*y by ring]
  change parity ((a+b)*x*y) = false ↔ paritySign (parity ((a+b)*x*y)) = 1
  cases parity ((a+b)*x*y) <;> norm_num [paritySign]

/- There are 7, 21, 27, 13, 3 and finally 0 compatible prefixes. -/
set_option synthInstance.maxSize 1400 in
set_option maxHeartbeats 3000000 in
theorem impossible :
    ∀ x : F8, x ≠ 0 →
    ∀ y : F8, y ≠ 0 → ok e2 e3 x y →
    ∀ z : F8, z ≠ 0 → ok e2 e4 x z → ok e3 e4 y z →
    ∀ u : F8, u ≠ 0 → ok e2 e5 x u → ok e3 e5 y u → ok e4 e5 z u →
    ∀ v : F8, v ≠ 0 → ok e2 e6 x v → ok e3 e6 y v → ok e4 e6 z v →
      ok e5 e6 u v →
    ∀ w : F8, w ≠ 0 → ok e2 e7 x w → ok e3 e7 y w → ok e4 e7 z w →
      ok e5 e7 u w → ok e6 e7 v w → False := by
  decide +kernel

lemma no_six (f : F8 → F8) (h : ∀ i, i ≠ 0 → i ≠ 1 → f i ≠ 0)
    (e : ∀ a b, ok a b (f a) (f b)) : False := by
  exact impossible _ (h e2 (by decide) (by decide)) _ (h e3 (by decide) (by decide))
    (e _ _) _ (h e4 (by decide) (by decide)) (e _ _) (e _ _)
    _ (h e5 (by decide) (by decide)) (e _ _) (e _ _) (e _ _)
    _ (h e6 (by decide) (by decide)) (e _ _) (e _ _) (e _ _) (e _ _)
    _ (h e7 (by decide) (by decide)) (e _ _) (e _ _) (e _ _) (e _ _) (e _ _)

lemma missing_pair (S : Finset F8) (h : 6 ≤ S.card) :
    ∃ a b : F8, a ≠ b ∧ ∀ i, i ≠ a → i ≠ b → i ∈ S := by
  obtain ⟨T,g,m⟩ := exists_subset_card_eq h
  have e : Tᶜ.card = 2 := by
    rw [card_compl,m,show Fintype.card F8 = 8 by decide +kernel]
  obtain ⟨a,b,u,t⟩ := card_eq_two.mp e
  refine ⟨a,b,u,fun i r s => g ?_⟩
  by_contra z
  have x : i ∈ Tᶜ := mem_compl.mpr z
  simp [t,r,s] at x

lemma few (f : F8 → F8) (e : ∀ a b, ok a b (f a) (f b)) :
    (univ.filter (fun a => f a ≠ 0)).card ≤ 5 := by
  by_contra! g
  obtain ⟨a,b,hab,h⟩ := missing_pair _ g
  have sqr : ∀ a b : F8, a ≠ b → ∃ s : F8, s ≠ 0 ∧ a + s*s = b := by decide +kernel
  obtain ⟨s,hs,he⟩ := sqr a b hab
  let t (i : F8) := a + s*s*i
  have n (i : F8) (hi : i ≠ 0) (hj : i ≠ 1) : f (t i) ≠ 0 := by
    have g' : t i ≠ a := by simp [t,hs,hi]
    have g'' : t i ≠ b := by
      unfold t
      rw [←he,ne_eq,add_right_inj]
      exact fun h' => hj (mul_left_cancel₀ (mul_ne_zero hs hs)
        (h'.trans (mul_one _).symm))
    exact (mem_filter.mp (h _ g' g'')).2
  refine no_six (fun i => s*f (t i)) (fun i a b => mul_ne_zero hs (n i a b)) ?_
  intro i j
  have k := e (t i) (t j)
  have u : t i + t j = s*s*(i+j) := by
    unfold t
    rw [add_add_add_comm,twice,zero_add,mul_add]
  unfold ok at *
  rw [show (i+j) * (s*f (t i)) * (s*f (t j)) = (t i+t j) * f (t i) * f (t j) by
    rw [u];ring]
  exact k

end Spread.Eight.Six
