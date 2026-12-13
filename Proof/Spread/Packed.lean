module

public import Spread.F8

/-! A small proof-producing compression device for finite linear relations.
An integer polynomial with all coefficients strictly smaller in absolute
value than B cannot vanish at B unless every coefficient vanishes.
We track an explicit bound. Equality here is exact, with no hashing or
probabilistic identity testing. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8 Finset

structure Pack where
  valid : Bool
  number : ℤ
  bound : ℕ
  deriving DecidableEq, Repr

namespace Pack

def base : ℤ := 100000000000000000000000000000000000000000000000000
def passes (p : Pack) : Bool := p.valid && (p.number == 0) && decide (p.bound < base.natAbs)
def none : Pack := ⟨false,0,0⟩
def nil : Pack := ⟨true,0,0⟩
def single (i : ℕ) : Pack := ⟨true,base^i,1⟩
def plus (p q : Pack) : Pack :=
  ⟨p.valid && q.valid,p.number+q.number,p.bound+q.bound⟩
def times (k : ℤ) (p : Pack) : Pack :=
  ⟨p.valid,k*p.number,k.natAbs*p.bound⟩
def diff (p q : Pack) : Pack := p.plus (q.times (-1))

def code (n : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range n, a i * base^i
def eval (n : ℕ) (a : ℕ → ℤ) (f : ℕ → ℝ) := ∑ i ∈ range n, (a i:ℝ) * f i

theorem unique {n : ℕ} {a : ℕ → ℤ} (h : code n a = 0)
    (p : ∀ i, (a i).natAbs < base.natAbs) (f : ℕ → ℝ) : eval n a f = 0 := by
  induction n generalizing a f with
  | zero => simp [eval]
  | succ n ih =>
    have e : code (n+1) a = (code n (fun i => a (i+1))) * base + a 0 := by
      simp only [code,sum_range_succ' _ n,pow_succ,pow_zero,mul_one,←mul_assoc,sum_mul]
    rw [e] at h
    have z : a 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ (p 0)
      exact ⟨-(code n (fun i => a (i+1))),by linarith only [h]⟩
    rw [z,add_zero] at h
    have y := (mul_eq_zero.mp h).resolve_right (show base ≠ 0 by decide)
    rw [eval,sum_range_succ',z,Int.cast_zero,zero_mul,add_zero]
    exact ih y (fun i => p (i+1)) (fun i => f (i+1))

def Sound (f : ℕ → ℝ) (p : Pack) (x : ℝ) : Prop :=
  p.valid = true → ∃ a : ℕ → ℤ, code 40 a = p.number ∧
    (∀ i, (a i).natAbs ≤ p.bound) ∧ eval 40 a f = x

namespace Sound
variable {f : ℕ → ℝ} {p q : Pack} {x y : ℝ}

theorem finish (h : Sound f p x) (e : p.passes = true) : x = 0 := by
  simp only [passes,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨a,c,b,k⟩ := h e.1.1
  rw [←k]
  exact unique (c.trans e.1.2) (fun i => lt_of_le_of_lt (b i) e.2) f

lemma bad : Sound f Pack.none x := fun e => by cases e

lemma zero : Sound f nil 0 := by
  intro _
  exact ⟨fun _ => 0,by simp [code,nil],by simp [nil],by simp [eval]⟩

lemma atom (i : ℕ) (h : i < 40) : Sound f (single i) (f i) := by
  intro _
  refine ⟨fun j => if i=j then 1 else 0,?_,?_,?_⟩
  · simp [code,single,ite_mul,h]
  · intro j
    by_cases k : i=j <;> simp [k,single]
  simp [eval,ite_mul,h,apply_ite]

lemma congr (h : Sound f p x) (e : x = y) : Sound f p y := e ▸ h

lemma add (h : Sound f p x) (g : Sound f q y) : Sound f (p.plus q) (x+y) := by
  intro e
  obtain ⟨e₁,e₂⟩ := Bool.and_eq_true _ _ |>.mp e
  obtain ⟨a,r,b,k⟩ := h e₁
  obtain ⟨c,s,d,l⟩ := g e₂
  refine ⟨fun i => a i+c i,?_,fun i =>
    le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (b i) (d i)),?_⟩
  · simp only [plus,←r,←s,code,add_mul,sum_add_distrib]
  simp only [←k,←l,eval,Int.cast_add,add_mul,sum_add_distrib]

lemma mul (z : ℤ) (h : Sound f p x) : Sound f (p.times z) ((z:ℝ)*x) := by
  intro e
  obtain ⟨a,r,b,k⟩ := h e
  refine ⟨fun i => z*a i,?_,?_,?_⟩
  · simp only [times,←r,code,mul_sum,mul_assoc]
  · intro i
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (b i)
  simp only [←k,eval,mul_sum,mul_assoc,Int.cast_mul]

lemma sub (h : Sound f p x) (g : Sound f q y) : Sound f (p.diff q) (x-y) := by
  apply (h.add (g.mul (-1))).congr
  simp [sub_eq_add_neg]

end Sound

def sum8 (p : F8 → Pack) : Pack :=
  (((p e0).plus (p e1)).plus ((p e2).plus (p e3))).plus
  (((p e4).plus (p e5)).plus ((p e6).plus (p e7)))

lemma sound8 {f : ℕ → ℝ} {p : F8 → Pack} {x : F8 → ℝ}
    (h : ∀ i, Sound f (p i) (x i)) : Sound f (sum8 p) (∑ i, x i) := by
  rw [F8.sum_all]
  apply ((((h e0).add (h e1)).add ((h e2).add (h e3))).add
    (((h e4).add (h e5)).add ((h e6).add (h e7)))).congr
  ring

def sumN : ℕ → (ℕ → Pack) → Pack
  | 0, _ => nil
  | n+1, p => (sumN n p).plus (p n)

lemma soundN {n : ℕ} {f : ℕ → ℝ} {p : ℕ → Pack} {x : ℕ → ℝ}
    (h : ∀ i, Sound f (p i) (x i)) :
    Sound f (sumN n p) (∑ i ∈ range n, x i) := by
  induction n with
  | zero => simpa only [sum_range_zero,sumN] using (Sound.zero (f:=f))
  | succ n ih => rw [sum_range_succ];exact ih.add (h n)

end Pack
end Spread.Eight.Five
