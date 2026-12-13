module

public import Spread.Permute

/-! Kernel checks after affine normalization. The three orbit lists
have 8, 6, 5 representatives. The exact integer tests use kernel
reduction. No numerical solver or extra axioms are required. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Quad
open F8

def zeroZero : List Quad :=
 [⟨e0,e0,e0,e0⟩,⟨e1,e1,e1,e1⟩,⟨e2,e2,e2,e2⟩,⟨e3,e3,e3,e3⟩,
  ⟨e4,e4,e4,e4⟩,⟨e5,e5,e5,e5⟩,⟨e6,e6,e6,e6⟩,⟨e7,e7,e7,e7⟩]

def zeroOne : List Quad :=
 [⟨e0,e0,e1,e1⟩,⟨e0,e2,e4,e6⟩,⟨e1,e3,e5,e7⟩,
  ⟨e2,e2,e3,e3⟩,⟨e4,e4,e5,e5⟩,⟨e6,e6,e7,e7⟩]

def oneZero : List Quad :=
 [⟨e0,e0,e0,e1⟩,⟨e0,e3,e5,e7⟩,⟨e2,e2,e6,e7⟩,⟨e2,e3,e4,e4⟩,⟨e4,e5,e6,e6⟩]

def reps (s t : F8) := if s = 1 then oneZero else
                       if t = 1 then zeroOne else zeroZero

def complete (s t : F8) : Prop :=
  ∀ i j k : F8, let a : Quad := ⟨i,j,k,i+j+k+s⟩
                a.τ = t → ∃ x ∈ reps s t, a ∈ orbit x

instance (s t : F8) : Decidable (complete s t) := by unfold complete; infer_instance

set_option maxHeartbeats 3000000 in
theorem lists : complete 0 0 ∧ complete 0 1 ∧ complete 1 0 := by decide +kernel

def vanishes (L : List Quad) : Prop := ∀ x ∈ L, ∀ y ∈ L, avg rawKernel x y = 0
instance (L : List Quad) : Decidable (vanishes L) := by unfold vanishes; infer_instance

set_option maxRecDepth 18000
private lemma row00_0 : ∀ y ∈ zeroZero, avg rawKernel ⟨e0,e0,e0,e0⟩ y = 0 := by decide +kernel
private lemma row00_1 : ∀ y ∈ zeroZero, avg rawKernel ⟨e1,e1,e1,e1⟩ y = 0 := by decide +kernel
private lemma row00_2 : ∀ y ∈ zeroZero, avg rawKernel ⟨e2,e2,e2,e2⟩ y = 0 := by decide +kernel
private lemma row00_3 : ∀ y ∈ zeroZero, avg rawKernel ⟨e3,e3,e3,e3⟩ y = 0 := by decide +kernel
private lemma row00_4 : ∀ y ∈ zeroZero, avg rawKernel ⟨e4,e4,e4,e4⟩ y = 0 := by decide +kernel
private lemma row00_5 : ∀ y ∈ zeroZero, avg rawKernel ⟨e5,e5,e5,e5⟩ y = 0 := by decide +kernel
private lemma row00_6 : ∀ y ∈ zeroZero, avg rawKernel ⟨e6,e6,e6,e6⟩ y = 0 := by decide +kernel
private lemma row00_7 : ∀ y ∈ zeroZero, avg rawKernel ⟨e7,e7,e7,e7⟩ y = 0 := by decide +kernel
theorem test00 : vanishes zeroZero := by
  unfold vanishes
  intro x hx
  simp only [zeroZero,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row00_0
  · exact row00_1
  · exact row00_2
  · exact row00_3
  · exact row00_4
  · exact row00_5
  · exact row00_6
  · exact row00_7

private lemma row01_0 : ∀ y ∈ zeroOne, avg rawKernel ⟨e0,e0,e1,e1⟩ y = 0 := by decide +kernel
private lemma row01_1 : ∀ y ∈ zeroOne, avg rawKernel ⟨e0,e2,e4,e6⟩ y = 0 := by decide +kernel
private lemma row01_2 : ∀ y ∈ zeroOne, avg rawKernel ⟨e1,e3,e5,e7⟩ y = 0 := by decide +kernel
private lemma row01_3 : ∀ y ∈ zeroOne, avg rawKernel ⟨e2,e2,e3,e3⟩ y = 0 := by decide +kernel
private lemma row01_4 : ∀ y ∈ zeroOne, avg rawKernel ⟨e4,e4,e5,e5⟩ y = 0 := by decide +kernel
private lemma row01_5 : ∀ y ∈ zeroOne, avg rawKernel ⟨e6,e6,e7,e7⟩ y = 0 := by decide +kernel
theorem test01 : vanishes zeroOne := by
  unfold vanishes
  intro x hx
  simp only [zeroOne,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row01_0
  · exact row01_1
  · exact row01_2
  · exact row01_3
  · exact row01_4
  · exact row01_5

private lemma row10_0 : ∀ y ∈ oneZero, avg rawKernel ⟨e0,e0,e0,e1⟩ y = 0 := by decide +kernel
private lemma row10_1 : ∀ y ∈ oneZero, avg rawKernel ⟨e0,e3,e5,e7⟩ y = 0 := by decide +kernel
private lemma row10_2 : ∀ y ∈ oneZero, avg rawKernel ⟨e2,e2,e6,e7⟩ y = 0 := by decide +kernel
private lemma row10_3 : ∀ y ∈ oneZero, avg rawKernel ⟨e2,e3,e4,e4⟩ y = 0 := by decide +kernel
private lemma row10_4 : ∀ y ∈ oneZero, avg rawKernel ⟨e4,e5,e6,e6⟩ y = 0 := by decide +kernel
theorem test10 : vanishes oneZero := by
  unfold vanishes
  intro x hx
  simp only [oneZero,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact row10_0
  · exact row10_1
  · exact row10_2
  · exact row10_3
  · exact row10_4

def normal (s t : F8) : Prop := (s=0 ∧ t=0) ∨ (s=0 ∧ t=1) ∨ (s=1 ∧ t=0)

lemma representative (a : Quad) (s t : F8) (hs : a.σ=s) (ht : a.τ=t) (hn : normal s t) :
    ∃ x ∈ reps s t, a ∈ orbit x := by
  have h : complete s t := by
    rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact lists.1
    · exact lists.2.1
    · exact lists.2.2
  have g := h a.i a.j a.k
  have r : (⟨a.i,a.j,a.k,a.i+a.j+a.k+s⟩:Quad) = a := by
    rw [←hs,σ,add_twice']
  simp only [r] at g
  exact g ht

theorem normal_zero {a b : Quad} (h : block a b) (hn : normal a.σ a.τ) :
    avg rawKernel a b = 0 := by
  obtain ⟨x,hx,ex⟩ := representative a _ _ rfl rfl hn
  obtain ⟨y,hy,ey⟩ := representative b _ _ h.1.symm h.2.symm hn
  have hz : vanishes (reps a.σ a.τ) := by
    rcases hn with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> rw [i,j]
    · exact test00
    · exact test01
    · exact test10
  rw [avg_orbit _ ex ey]
  exact hz x hx y hy
end Spread.Eight.Quad
