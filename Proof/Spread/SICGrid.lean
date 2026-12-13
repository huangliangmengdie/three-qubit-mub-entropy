module

public import Spread.Upper

/-! On a Pauli SIC fiducial the tiles, multiplied by 9/2, are integral.
Each active row has squared length 4. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
open scoped ComplexConjugate

namespace MapRows
variable {K : Type} [Field K] [System K] [Fintype K] {U : Vec K → Vec K}

lemma bias_sq (m : MapRows U) (v : Vec K) (b : Rows K) (x : K) :
    r (U v) (m.row b) (m.label b x)^2 = r v b x ^ 2 := by
  obtain ⟨s,hs,e⟩ := m.action b x
  have g : pair (U v) (op (m.row b) (m.label b x) (U v)) =
      s * pair v (op b x v) := by
    rw [←m.iso v (op b x v)]
    simp only [pair,e,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold r
  rw [g,Complex.re_ofReal_mul,mul_pow,hs,one_mul]

end MapRows

namespace Eight.SIC
open F8

lemma preserve {U : State → State} (m : MapRows U) (hm : ∀ a, m.label a 0 = 0)
    {v : State} (hv : PauliSIC v) : PauliSIC (U v) := by
  intro b y hy
  obtain ⟨a,rfl⟩ := m.row.surjective b
  obtain ⟨x,rfl⟩ := (m.label a).surjective y
  rw [m.bias_sq]
  exact hv a x fun e => hy (by rw [e,hm])

theorem chart_sic {v : State} (hv : PauliSIC v) (b : Rows F8) : PauliSIC (chart v b) := by
  cases b with
  | none => exact hv
  | some t =>
    have g : ∀ a, (rotMap (K:=F8)).label a 0 = 0 := by
      rintro (_|a)
      · rfl
      change swapLabel (some a) 0 = 0
      by_cases e : a=0 <;> simp [swapLabel,e]
    exact preserve rotMap g (preserve (shearMap t) (fun _ => rfl) hv)

variable {v : State} (hv : PauliSIC v)
include hv

lemma coeff_size {x : F8} (hx : x ≠ 0) (z : F8) :
    Complex.normSq (coeff v x z) = 1/9 := by
  have h := factor_coeff v v (some (z/x)) x
  rw [expect] at h
  simp only [freq,disp,phase,div_mul_cancel₀ z hx] at h
  have g := congrArg Complex.normSq h
  rw [Complex.normSq_ofReal,←sq,hv _ x hx,map_mul,q_norm,one_mul] at g
  exact g.symm

lemma edge_size {k x : F8} (hx : c (k*x) = -1) (z : F8) :
    edge v k x z ^ 2 = 1/81 := by
  have nx : x ≠ 0 := by intro e;norm_num [e] at hx
  have h : Complex.normSq (coeff v x z * conj (coeff v x (z+k))) = 1/81 := by
    rw [map_mul,Complex.normSq_conj,coeff_size hv nx,coeff_size hv nx];norm_num
  rw [Complex.normSq_apply,edge_pure v hx,zero_mul,zero_add,←sq] at h
  exact h

lemma row_length {k a : F8} (hk : k ≠ 0) (ha : active a) :
    tile v k a e1^2 + tile v k a e3^2 + tile v k a e5^2 + tile v k a e7^2 =
    16/81 := by
  have h := tile_square_walsh v hk a 0
  have e : c (k*(a/k)) = -1 := by rw [mul_div_cancel₀ _ hk];exact ha
  simp only [zero_mul,c_zero,one_mul,add_zero,←sq,edge_size hv e,
    dimension,sum_const,card_univ,nsmul_eq_mul,
    show (Fintype.card F8:ℝ) = 8 from dimension] at h
  rw [trim (fun x hx => by simp [tile_vanish v hx])] at h
  linarith only [h]

omit hv in
lemma four_signed (p q r s : ℝ) (hp : p^2=1/81) (hq : q^2=1/81)
    (hr : r^2=1/81) (hs : s^2=1/81) :
    (p+q+r+s)^2=0 ∨ (p+q+r+s)^2=4/81 ∨ (p+q+r+s)^2=16/81 := by
  have h (x : ℝ) (e : x^2=1/81) : x=1/9 ∨ x=-(1/9) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [e];norm_num)
  rcases h _ hp with u|u <;> rcases h _ hq with w|w <;>
    rcases h _ hr with y|y <;> rcases h _ hs with z|z <;> norm_num [u,w,y,z]

theorem entries {k a b : F8} (hk : k ≠ 0) (ha : active a) (hb : active b) :
    tile v k a b ^ 2 = 0 ∨ tile v k a b ^ 2 = 4/81 ∨ tile v k a b ^ 2 = 16/81 := by
  let f (z : F8) := c (b/k*(k*z)) * edge v k (a/k) (k*z)
  have h (z : F8) : f (z+1) = f z := by
    simp only [f,mul_add,mul_one,c_add,div_mul_cancel₀ _ hk,
      show c b = -1 from hb,edge_reverse];ring
  have g (z : F8) : f z^2=1/81 := by
    unfold f
    rw [mul_pow,c_sq,one_mul,edge_size hv (by rw [mul_div_cancel₀ _ hk];exact ha)]
  have t : tile v k a b = f e0 + f e2 + f e4 + f e6 := by
    unfold tile rect walsh
    rw [←scale hk (fun z => c (b/k*z) * edge v k (a/k) z)]
    change (∑ z, f z) / 2 = _
    rw [sum_all,show e1=e0+1 by rfl,show e3=e2+1 by rfl,
        show e5=e4+1 by rfl,show e7=e6+1 by rfl,h,h,h,h]
    ring
  rw [t]
  exact four_signed _ _ _ _ (g e0) (g e2) (g e4) (g e6)

end Eight.SIC
end Spread
