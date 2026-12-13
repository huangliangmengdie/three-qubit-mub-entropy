module

public import Spread.DiagonalFive

/-! Linear expressions for both averaged quantities. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8 Finset

lemma avg_sum {ι : Type} [Fintype ι] (v : State) (f : ι → State → ℝ) :
    avg v (fun w => ∑ i, f i w) = ∑ i, avg v (f i) := sum_comm
lemma avg_mul (v : State) (c : ℝ) (f : State → ℝ) :
    avg v (fun w => c*f w) = c * avg v f := (mul_sum _ _ _).symm
lemma avg_sub (v : State) (f g : State → ℝ) :
    avg v (fun w => f w - g w) = avg v f - avg v g := sum_sub_distrib _ _
lemma avg_fixed (v : State) (f : State → ℝ) (c : ℝ)
    (h : ∀ s : Record v, f (rep s) = c) : avg v f = mass v * c := by
  simp only [avg,h,sum_const,card_univ,nsmul_eq_mul,mass]

def in3 (w : State) := ∑ i, ∑ j, p0 w i*p0 w i*p0 w i*p0 w j
def in22 (w : State) := ∑ i, ∑ j, p0 w i*p0 w i*p0 w j*p0 w j
def in4 (w : State) := ∑ i, ∑ j, ∑ k, ∑ l, p0 w i*p0 w j*p0 w k*p0 w l
def inX (w : State) := ∑ i, ∑ j, ∑ k, p0 w i*p0 w j*p0 w k*p0 w (i+j+k)

lemma in3_form (w : State) : in3 w = pmom w 3 * weight w := by
  simp only [in3,pmom,←mul_sum,←sum_mul]
  simp [weight,p0,pow_succ]
lemma in22_form (w : State) : in22 w = (pmom w 2)^2 := by
  simp only [in22,pmom,sq,mul_assoc,←mul_sum]
  rw [sum_mul]
  simp only [mul_assoc]
lemma in4_form (w : State) : in4 w = weight w ^ 4 := by
  simp only [in4,←mul_sum,←sum_mul,weight,p0];ring

lemma inX_form (w : State) : 8 * inX w = fourth w := by
  apply Complex.ofReal_injective
  rw [←Quad.tsum_xor]
  simp only [Quad.trace4,Quad.expand,Quad.hit_apply,Quad.σ,add_iff,
    Fintype.sum_ite_eq,Quad.pd,inX,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_ofNat]

def Dvec (f : F8 → F8 → F8 → F8 → ℝ) :=
  4608 * ((∑ i, ∑ j, f i i i j) - (∑ i, ∑ j, f i i j j))
def Gvec (f : F8 → F8 → F8 → F8 → ℝ) :=
  128 * (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) -
    576 * (∑ i, ∑ j, ∑ k, f i j k (i+j+k))

theorem D_value (v : State) : mass v * D v = Dvec (diag v) := by
  have e (u : State) (hu : UnitState u) : 64 * ((∑ b, in3 (chart u b)) -
      ∑ b, in22 (chart u b)) = D u := by
    have p (b : Rows F8) : second (r u b) = 8 * pmom (chart u b) 2 := by
      simp only [second_prob,dimension,pmom,p0_chart]
    simp only [in3_form,in22_form,chart_weight,show weight u=1 from hu,mul_one,D,
      variance,sum_sub_distrib,third_sum,powerSum_eq,p,mul_pow,←mul_sum]
    norm_num;ring
  have p := avg_fixed v (fun u => 64 * ((∑ b, in3 (chart u b)) - ∑ b, in22 (chart u b)))
    (D v) (fun s => (e _ (facts s).unit).trans (facts s).keepD)
  rw [avg_mul _ _ (fun u => (∑ b, in3 (chart u b)) - ∑ b, in22 (chart u b)),
    avg_sub _ (fun u => ∑ b, in3 (chart u b)) (fun u => ∑ b, in22 (chart u b)),
    avg_rows _ in3 (by intro u w h;simp only [in3,h]),
    avg_rows _ in22 (by intro u w h;simp only [in22,h])] at p
  have i : avg v in3 = 8 * ∑ x, ∑ y, diag v x x x y := by
    unfold in3
    simp only [avg_sum,←shift3,m4]
  have j : avg v in22 = 8 * ∑ x, ∑ y, diag v x x y y := by
    unfold in22
    simp only [avg_sum,←shift22,m4]
  rw [i,j] at p
  rw [←p,Dvec];ring

theorem G_value (v : State) : mass v * G v = Gvec (diag v) := by
  have e (u : State) (hu : UnitState u) :
      16 * in4 u - 8 * ∑ b, inX (chart u b) = G u := by
    rw [g_sum hu,in4_form,show weight u=1 from hu,one_pow,mul_one,mul_sum]
    simp only [inX_form]
  have p := avg_fixed v (fun u => 16 * in4 u - 8 * ∑ b, inX (chart u b))
    (G v) (fun s => (e _ (facts s).unit).trans (facts s).keepG)
  rw [avg_sub _ (fun u => 16*in4 u) (fun u => 8*∑ b, inX (chart u b)),avg_mul _ _ in4,
    avg_mul _ _ (fun u => ∑ b, inX (chart u b)),
    avg_rows _ inX (by intro u w h;simp only [inX,h])] at p
  have i : avg v in4 = 8 * ∑ x, ∑ y, ∑ z, ∑ l, diag v x y z l := by
    unfold in4
    simp only [avg_sum,←shift4,m4]
  have j : avg v inX = 8 * ∑ x, ∑ y, ∑ z, diag v x y z (x+y+z) := by
    unfold inX
    simp only [avg_sum,←shiftX,m4]
  rw [i,j] at p
  rw [←p,Gvec];ring

end Spread.Eight.Five
