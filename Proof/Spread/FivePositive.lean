module

public import Spread.FiveRelations

/-! A squared norm of a quintic of bidegree (3,2) is positive on the
averaged fifth moments. The number of monomials and the list of
integer coefficients are arbitrary. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8 Finset Pent
open scoped ComplexConjugate
open Pack (Sound)

def merge (a b : Pent) : Pent := ⟨a.i,a.j,a.k,b.l,b.m⟩
def word (w : State) (a : Pent) := w a.i*w a.j*w a.k*conj (w a.l*w a.m)

lemma merge_word (w : State) (a b : Pent) :
    mon w (merge a b) (merge b a) = conj (word w a)*word w b := by
  simp only [mon,merge,prod,word,map_mul,starRingEnd_self_apply];ring

def quintic (n : ℕ) (p : ℕ → Pent) (z : ℕ → ℤ) (w : State) : ℂ :=
  ∑ i ∈ range n, (z i:ℂ)*word w (p i)
def normForm (n : ℕ) (p : ℕ → Pent) (z : ℕ → ℤ) (v : State) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ((z i*z j:ℤ):ℝ) *
    moment v (merge (p i) (p j)) (merge (p j) (p i))

lemma square_expansion (n : ℕ) (p : ℕ → Pent) (z : ℕ → ℤ) (v : State) :
    normForm n p z v = avg v (fun w => Complex.normSq (quintic n p z w)) := by
  have e (w : State) : Complex.normSq (quintic n p z w) =
      ∑ i ∈ range n, ∑ j ∈ range n, ((z i*z j:ℤ):ℝ) *
        (mon w (merge (p i) (p j)) (merge (p j) (p i))).re := by
    rw [←Complex.ofReal_re (Complex.normSq _),Complex.normSq_eq_conj_mul_self]
    simp only [quintic,map_sum,map_mul,sum_mul,mul_sum,Complex.re_sum,map_intCast]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [merge_word,←Complex.re_ofReal_mul,Complex.ofReal_intCast,Int.cast_mul]
    congr 1
    ring
  simp only [avg,e,normForm,moment,momentC,total,Complex.re_sum,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem norm_nonneg (n : ℕ) (p : ℕ → Pent) (z : ℕ → ℤ) (v : State) :
    0 ≤ normForm n p z v := by
  rw [square_expansion]
  exact sum_nonneg fun _ _ => Complex.normSq_nonneg _

def packedNorm (n : ℕ) (p : ℕ → Pent) (z : ℕ → ℤ) : Pack :=
  Pack.sumN n fun i => Pack.sumN n fun j =>
    (encode (merge (p i) (p j)) (merge (p j) (p i))).times (z i*z j)

lemma norm_sound (n : ℕ) (p : ℕ → Pent) (z : ℕ → ℤ) (v : State) :
    Sound (indexValue v) (packedNorm n p z) (normForm n p z v) := by
  apply Pack.soundN;intro i
  apply Pack.soundN;intro j
  exact (encode_sound v _ _).mul _

end Spread.Eight.Five
