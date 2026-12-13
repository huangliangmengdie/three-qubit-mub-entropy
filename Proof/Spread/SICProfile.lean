module

public import Spread.SICSign

/-! There are exactly two possible row profiles for a Pauli SIC.
The sign product fixes the parity of 12p. The first two moments
then determine all multiplicities. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.SIC
open F8 Finset

def evenP (p : ℝ) := p=0 ∨ p=1/6 ∨ p=1/3
def oddP (p : ℝ) := p=1/12 ∨ p=1/4 ∨ p=5/12

set_option maxHeartbeats 3500000 in
lemma seven_signs (a b c d e f g : ℝ) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1)
    (hd : d^2=1) (he : e^2=1) (hf : f^2=1) (hg : g^2=1) :
    let p := (3+a+b+c+d+e+f+g)/24
    0 ≤ p → if a*b*c*d*e*f*g = -1 then evenP p else oddP p := by
  rcases sq_eq_one_iff.mp ha with rfl|rfl <;> rcases sq_eq_one_iff.mp hb with rfl|rfl <;>
    rcases sq_eq_one_iff.mp hc with rfl|rfl <;> rcases sq_eq_one_iff.mp hd with rfl|rfl <;>
    rcases sq_eq_one_iff.mp he with rfl|rfl <;> rcases sq_eq_one_iff.mp hf with rfl|rfl <;>
    rcases sq_eq_one_iff.mp hg with rfl|rfl <;> norm_num [evenP,oddP]

lemma dichotomy {v : State} (hv : UnitState v) (hs : PauliSIC v) (b : Rows F8) :
    (∀ i, evenP (prob v b i)) ∨ (∀ i, oddP (prob v b i)) := by
  let u (x) := 3 * r v b x
  let t (i x : F8) := c (i*x) * u x
  have p (i : F8) :
      prob v b i = (3 + t i e1 + t i e2 + t i e3 + t i e4 + t i e5 + t i e6 + t i e7)/24 := by
    have e := inverse v b i
    rw [dimension,walsh,sum_all,show e0=(0:F8) from rfl,r_zero,
      show weight v=1 from hv,mul_zero,c_zero] at e
    unfold t u
    linarith only [e]
  have e (i : F8) :
      t i e1*t i e2*t i e3*t i e4*t i e5*t i e6*t i e7 =
      u e1*u e2*u e3*u e4*u e5*u e6*u e7 := by
    have g : c (i*e1)*c (i*e2)*c (i*e3)*c (i*e4)*c (i*e5)*c (i*e6)*c (i*e7) = 1 := by
      simp only [←c_add,←mul_add,show e1+e2+e3+e4+e5+e6+e7=(0:F8) by rfl,mul_zero,c_zero]
    unfold t
    conv_rhs => rw [←one_mul (_*_ ),←g]
    ring
  have h (i x : F8) (hx : x ≠ 0) : (t i x)^2 = 1 := by
    unfold t u
    rw [mul_pow,c_sq,one_mul,mul_pow,hs b x hx]
    norm_num
  have q (i : F8) := seven_signs _ _ _ _ _ _ _
    (h i e1 (by decide)) (h i e2 (by decide)) (h i e3 (by decide))
    (h i e4 (by decide)) (h i e5 (by decide)) (h i e6 (by decide)) (h i e7 (by decide))
  simp only [←p,e] at q
  by_cases g : u e1*u e2*u e3*u e4*u e5*u e6*u e7 = -1
  · left;exact fun i => by simpa only [g,ite_true] using q i (Complex.normSq_nonneg _)
  right;exact fun i => by simpa only [g,ite_false] using q i (Complex.normSq_nonneg _)

lemma interpolate_even {p : F8 → ℝ} (m : ∑ i, p i = 1) (n : ∑ i, p i ^ 2 = 2/9)
    (h : ∀ i, evenP (p i)) (f : ℝ → ℝ) :
    ∑ i, f (p i) = 3*f 0 + 4*f (1/6) + f (1/3) := by
  let A := f 0
  let B := -9*f 0 + 12*f (1/6) - 3*f (1/3)
  let C := 18*f 0 - 36*f (1/6) + 18*f (1/3)
  have e (i) : f (p i) = A + B*p i + C*p i^2 := by
    rcases h i with g|g|g <;> rw [g] <;> unfold A B C <;> ring
  simp only [e,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    show (Fintype.card F8:ℝ)=8 from dimension,←mul_sum,m,n]
  unfold A B C; ring

lemma interpolate_odd {p : F8 → ℝ} (m : ∑ i, p i = 1) (n : ∑ i, p i ^ 2 = 2/9)
    (h : ∀ i, oddP (p i)) (f : ℝ → ℝ) :
    ∑ i, f (p i) = 7*f (1/12) + f (5/12) := by
  let A := (15*f (1/12)-10*f (1/4)+3*f (5/12))/8
  let B := -12*f (1/12)+18*f (1/4)-6*f (5/12)
  let C := 18*f (1/12)-36*f (1/4)+18*f (5/12)
  have e (i) : f (p i) = A + B*p i + C*p i^2 := by
    rcases h i with g|g|g <;> rw [g] <;> unfold A B C <;> ring
  simp only [e,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    show (Fintype.card F8:ℝ)=8 from dimension,←mul_sum,m,n]
  unfold A B C; ring

lemma row_data {v : State} (hv : UnitState v) (hs : PauliSIC v) (b : Rows F8) :
    second (r v b) = 16/9 ∧ magic (r v b) = 56/81 ∧
    (∑ i, prob v b i ^ 2) = 2/9 := by
  have g (x : F8) : r v b x^2 = if x=0 then 1 else 1/9 := by
    by_cases h : x=0
    · simp [h,show weight v=1 from hv]
    rw [ite_eq_right h,hs b x h]
  have e : second (r v b) = 16/9 ∧ magic (r v b) = 56/81 := by
    norm_num [second,magic,sum_all,g,show e0=(0:F8) from rfl]
  have u := second_prob v b
  rw [dimension] at u
  exact ⟨e.1,e.2,by linarith only [u,e.1]⟩

theorem profiles {v : State} (hv : UnitState v) (hs : PauliSIC v) (b : Rows F8) :
    (∀ f : ℝ → ℝ, ∑ i, f (prob v b i) = 3*f 0 + 4*f (1/6) + f (1/3)) ∨
    (∀ f : ℝ → ℝ, ∑ i, f (prob v b i) = 7*f (1/12) + f (5/12)) := by
  obtain ⟨_,_,n⟩ := row_data hv hs b
  rcases dichotomy hv hs b with a|a
  · exact Or.inl (interpolate_even (normalization hv b) n a)
  exact Or.inr (interpolate_odd (normalization hv b) n a)

end Spread.Eight.SIC
