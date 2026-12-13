module

public import Spread.PathData

/-! An explicit real one-parameter path through a three-qubit Pauli SIC
fiducial. All 72 Born probabilities are rational functions of the parameter. -/
@[expose] public section
noncomputable section
namespace Spread.Eight

def PauliSIC (v : State) : Prop :=
  ∀ b x, x ≠ 0 → r v b x ^ 2 = 1/9

lemma probZ (w : Exact.Word) (b i) :
    prob (Exact.unpack w) b i = (Exact.coeffs w b i:ℝ) / 8 := by
  have e : Exact.state w 1 = Exact.unpack w := by funext i; simp [Exact.state,Exact.unpack]
  simpa [e] using Exact.state_prob w
    (by norm_num : (0:ℝ)<1) b i

namespace Path
open F8 Finset Exact Kind
open scoped ComplexConjugate

def size (t : ℝ) := 12+8*t+20*t^2
def vector (t : ℝ) : State :=
  fun i => (unpack w i + t * unpack d i) / (Real.sqrt (size t):ℂ)

def dist (t : ℝ) (k : Kind) :=
  ((num k).1 + t * (num k).2.1 + t^2 * (num k).2.2) / size t

lemma size_pos (t : ℝ) : 0 < size t := by
  unfold size
  nlinarith only [sq_nonneg (5*t+1)]

lemma combine : unpack wd = fun i => unpack w i + unpack d i := by
  funext i
  cases i <;> apply Complex.ext <;> norm_num [unpack,w,d,wd,eight,Exact.val]

lemma scale_prob (t : ℝ) (a b : ℂ) :
    Complex.normSq ((a+t*b)/(Real.sqrt (size t):ℂ)) =
    (Complex.normSq a + t*(Complex.normSq (a+b)-Complex.normSq a-Complex.normSq b) +
      t^2 * Complex.normSq b)/size t := by
  rw [map_div₀,Complex.normSq_ofReal,←sq,Real.sq_sqrt (size_pos t).le]
  congr 1
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

lemma prob_path (t : ℝ) (b i) :
    prob (vector t) b i = dist t (kind b i) := by
  have a (v : State) :
      pair v (vector t) = (pair v (unpack w) + t * pair v (unpack d)) / (Real.sqrt (size t):ℂ) := by
    simp only [pair,vector,mul_div_assoc',←sum_div,mul_add,sum_add_distrib]
    simp only [mul_left_comm _ (t:ℂ),←mul_sum]
  have s (v : State) : pair v (unpack w)+pair v (unpack d) = pair v (unpack wd) := by
    simp [combine,pair,mul_add,sum_add_distrib]
  obtain ⟨x,y,z⟩ := data b i
  rw [prob,a,scale_prob,s]
  change (prob (unpack w) b i +
     t*(prob (unpack wd) b i - prob (unpack w) b i - prob (unpack d) b i) +
     t^2 * prob (unpack d) b i) / size t = _
  simp only [probZ,x,y,z,dist,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
  ring

theorem unit (t : ℝ) : UnitState (vector t) := by
  unfold UnitState
  rw [←prob_total _ none,sum_all]
  simp only [prob_path,kind,nine,eight,dist,num]
  push_cast
  have e := (size_pos t).ne'
  field_simp
  unfold size
  ring

def loss (q : ℝ) := -q * Real.log q

theorem profile (t : ℝ) :
    uncertainty (vector t) * Real.log 2 =
      7*(3*loss (dist t up) + loss (dist t down) + loss (dist t peak) + 3*loss (dist t tiny)) +
      2*(7*loss (dist t minor) + loss (dist t major)) := by
  simp only [uncertainty,entropy,←sum_div,div_mul_cancel₀ _ log2_pos.ne',prob_path]
  exact counts (fun k => loss (dist t k))

lemma at_zero : vector 0 = state w 12 := by
  funext i
  simp [vector,state,unpack,size]

theorem sic : PauliSIC (vector 0) := by
  have h : ∀ b x, x ≠ (0:F8) → wTable b x ^ 2 = (16:ℤ) := by decide +kernel
  intro b x hx
  rw [at_zero,state_r _ (by norm_num),raw_w,div_pow,←Int.cast_pow,h b x hx]
  norm_num

end Path
end Spread.Eight
