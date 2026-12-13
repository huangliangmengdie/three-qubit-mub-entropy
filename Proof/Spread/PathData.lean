module

public import Spread.Gaussian
public import Spread.Entropy

/-! Two Gaussian integer vectors and the three bias tables for the
polarization identity. Position zero is the computational row. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Path
open F8 Finset Exact

def w : Word :=
  eight (1,-1) (0,0) (-1,1) (0,0) (-1,1) (2,0) (-1,-1) (0,0)

def wTable : Rows F8 → F8 → ℤ := nine
  (eight 12 4 (-4) 4 4 (-4) (-4) 4)
  (eight 12 (-4) (-4) (-4) (-4) 4 4 (-4))
  (eight 12 4 (-4) 4 (-4) (-4) 4 4)
  (eight 12 4 (-4) (-4) (-4) 4 4 4)
  (eight 12 (-4) 4 (-4) 4 4 4 (-4))
  (eight 12 (-4) (-4) 4 4 (-4) (-4) 4)
  (eight 12 4 (-4) (-4) (-4) (-4) 4 4)
  (eight 12 4 4 4 (-4) (-4) (-4) 4)
  (eight 12 (-4) (-4) 4 (-4) 4 4 4)

set_option maxHeartbeats 6000000 in
lemma raw_w : ∀ b x, raw w b x = wTable b x := by decide +kernel

def d : Word :=
  eight (1,-1) (-2,0) (-1,1) (-2,0) (1,-1) (0,0) (-1,-1) (0,-2)

def dTable : Rows F8 → F8 → ℤ := nine
  (eight 20 (-4) 4 (-4) (-4) 4 4 (-4))
  (eight 20 4 4 4 4 (-4) (-4) 4)
  (eight 20 (-4) 4 (-4) 4 4 (-4) (-4))
  (eight 20 (-4) 4 4 4 (-4) (-4) (-4))
  (eight 20 4 (-4) 4 (-4) (-4) (-4) 4)
  (eight 20 (-12) (-12) 12 12 (-12) (-12) 12)
  (eight 20 12 (-12) (-12) (-12) (-12) 12 12)
  (eight 20 (-4) (-4) (-4) 4 4 4 (-4))
  (eight 20 4 4 (-4) 4 (-4) (-4) (-4))

set_option maxHeartbeats 6000000 in
lemma raw_d : ∀ b x, raw d b x = dTable b x := by decide +kernel

def wd : Word :=
  eight (2,-2) (-2,0) (-2,2) (-2,0) (0,0) (2,0) (-2,-2) (0,-2)

def wdTable : Rows F8 → F8 → ℤ := nine
  (eight 40 8 8 8 (-8) (-8) 8 8)
  (eight 40 8 (-8) (-8) (-8) 8 (-8) 8)
  (eight 40 (-8) (-8) 8 (-8) (-8) (-8) (-8))
  (eight 40 (-8) 8 8 (-8) 8 8 8)
  (eight 40 8 (-8) 8 8 8 8 (-8))
  (eight 40 (-24) (-24) 24 24 (-24) (-24) 24)
  (eight 40 24 (-24) (-24) (-24) (-24) 24 24)
  (eight 40 (-8) 8 8 8 8 (-8) 8)
  (eight 40 8 (-8) 8 8 (-8) 8 8)

set_option maxHeartbeats 6000000 in
lemma raw_wd : ∀ b x, raw wd b x = wdTable b x := by decide +kernel

inductive Kind where
  | up | down | peak | tiny | minor | major
  deriving DecidableEq, Repr

open Kind

/-- Type of each of the 72 probabilities along the real parameter path. -/
def kind : Rows F8 → F8 → Kind := nine
  (eight up tiny up tiny down peak up tiny)
  (eight tiny down tiny up up tiny up peak)
  (eight down tiny up tiny tiny up peak up)
  (eight up tiny tiny up down tiny peak up)
  (eight up peak tiny down up tiny tiny up)
  (eight minor minor minor minor minor major minor minor)
  (eight minor minor minor minor minor minor major minor)
  (eight up tiny peak up tiny up down tiny)
  (eight up tiny tiny down tiny up up peak)

def num : Kind → ℤ × ℤ × ℤ
  | up    => (2,4,2)
  | down  => (2,-4,2)
  | peak  => (4,0,0)
  | tiny  => (0,0,4)
  | minor => (1,0,1)
  | major => (5,8,13)

def integerBias (t : Rows F8 → F8 → ℤ) (a : Rows F8) (i : F8) :=
  sum8 (fun x => signZ (i*x) * t a x)

set_option maxHeartbeats 4000000 in
lemma coefficients : ∀ b i,
    integerBias wTable b i = 8 * (num (kind b i)).1 ∧
    integerBias dTable b i = 8 * (num (kind b i)).2.2 ∧
    integerBias wdTable b i =
      8 * ((num (kind b i)).1 + (num (kind b i)).2.1 + (num (kind b i)).2.2) := by
  decide +kernel

lemma data (b i) : coeffs w b i = 8 * (num (kind b i)).1 ∧
    coeffs d b i = 8 * (num (kind b i)).2.2 ∧
    coeffs wd b i =
      8 * ((num (kind b i)).1 + (num (kind b i)).2.1 + (num (kind b i)).2.2) := by
  simp only [coeffs,raw_w,raw_d,raw_wd]
  exact coefficients b i

theorem counts (f : Kind → ℝ) :
    ∑ b, ∑ i, f (kind b i) =
      7*(3*f up + f down + f peak + 3*f tiny) +
      2*(7*f minor + f major) := by
  rw [Fintype.sum_option,sum_all]
  simp only [sum_all,kind,nine,eight]
  ring

end Spread.Eight.Path
