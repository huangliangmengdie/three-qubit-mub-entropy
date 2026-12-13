module

public import Spread.Fano
public import Spread.MUB

/-! Four-copy kernels for the eight-dimensional moment identity.
An ordered quadruple carries a total and a second elementary symmetric
function. These are precisely the two labels selected by averaging the
finite measurement bases. -/
@[expose] public section
noncomputable section
namespace Spread.Eight
open Finset F8
open scoped ComplexConjugate

structure Quad where
  i : F8
  j : F8
  k : F8
  l : F8
  deriving DecidableEq, Repr

namespace Quad
def equiv : Quad ≃ F8 × F8 × F8 × F8 where
  toFun a := (a.i,a.j,a.k,a.l)
  invFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Quad := Fintype.ofEquiv _ equiv.symm
lemma expand {A : Type} [AddCommMonoid A] (f : Quad → A) :
    ∑ a, f a = ∑ i, ∑ j, ∑ k, ∑ l, f ⟨i,j,k,l⟩ := by
  rw [←Equiv.sum_comp equiv.symm]
  simp only [Fintype.sum_prod_type]; rfl

def σ (a : Quad) := a.i+a.j+a.k+a.l
def τ (a : Quad) := a.i*a.j+(a.i+a.j)*a.k+(a.i+a.j+a.k)*a.l
def flat (a : Quad) : Prop := a.i=a.j ∧ a.j=a.k ∧ a.k=a.l
instance (a : Quad) : Decidable (flat a) := inferInstanceAs (Decidable (_ = _ ∧ _ = _ ∧ _ = _))

def delta (a b : Quad) : Quad := ⟨a.i+b.i,a.j+b.j,a.k+b.k,a.l+b.l⟩
def aff (u x : F8) (a : Quad) : Quad := ⟨u*a.i+x,u*a.j+x,u*a.k+x,u*a.l+x⟩
def prod (v : State) (a : Quad) := v a.i * v a.j * v a.k * v a.l
def mon (v : State) (a b : Quad) := conj (prod v a) * prod v b

def ev (v : State) (F : Quad → Quad → ℂ) := ∑ a, ∑ b, mon v a b * F a b

lemma ev_add (v : State) (F H : Quad → Quad → ℂ) :
  ev v (fun a b => F a b + H a b) = ev v F + ev v H := by simp [ev,mul_add,sum_add_distrib]
lemma ev_sub (v : State) (F H : Quad → Quad → ℂ) :
  ev v (fun a b => F a b - H a b) = ev v F - ev v H := by simp [ev,mul_sub,sum_sub_distrib]
lemma ev_mul (v : State) (z : ℂ) (F : Quad → Quad → ℂ) :
  ev v (fun a b => z * F a b) = z * ev v F := by
  simp only [ev,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma ev_sum {X : Type} [Fintype X] (v : State) (F : X → Quad → Quad → ℂ) :
  ev v (fun a b => ∑ x, F x a b) = ∑ x, ev v (F x) := by
  simp only [ev,mul_sum]
  rw [sum_comm (f:=fun x a => ∑ b, mon v a b * F x a b)]
  exact sum_congr rfl fun _ _ => sum_comm

def tag (p : Prop) [Decidable p] : ℤ := if p then 1 else 0
def hit (p : Prop) [Decidable p] : ℂ := if p then 1 else 0
@[simp] lemma cast_tag (p : Prop) [Decidable p] : (tag p : ℂ) = hit p := by
  simp [tag,hit]
lemma hit_and (p q : Prop) [Decidable p] [Decidable q] :
    hit (p ∧ q) = hit p * hit q := by by_cases hp : p <;> simp [hit,hp]
lemma hit_apply (p : Prop) [Decidable p] (z : ℂ) : z * hit p = if p then z else 0 := by
  by_cases hp : p <;> simp [hit,hp]
lemma hit_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    hit p = hit q := by simp [hit,h]
lemma tag_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    tag p = tag q := by simp [tag,h]

def block (a b : Quad) : Prop := σ a = σ b ∧ τ a = τ b
instance (a b : Quad) : Decidable (block a b) := inferInstanceAs (Decidable (_ = _ ∧ _ = _))

def localPart (a b : Quad) : ℤ :=
  tag (a.flat ∧ b.flat) + tag (a = b) *
    (-24*tag a.flat + 16*tag (a.i=a.j ∧ a.j=a.k) +
       18*tag (a.i=a.j ∧ a.k=a.l) - 3*tag (a.σ=0) - 9)

def finitePart (a b : Quad) : ℤ :=
  2*tag (a.σ=0) - 6 + 32*tag (a.l=b.l) +
    36*tag (a.i+a.j=b.i+b.j) - 48*tag (flat (delta a b))

def rawKernel (a b : Quad) := 16 * localPart a b + tag (block a b) * finitePart a b

end Quad
end Spread.Eight
