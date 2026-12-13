module

public import Spread.WalshFive

/-! Express D and G in the finite fifth-moment average. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open Pent F8 Finset
open scoped ComplexConjugate

def avg (v : State) (f : State → ℝ) := ∑ s : Record v, f (rep s)
def mass (v : State) : ℝ := Fintype.card (Record v)
lemma mass_pos {v : State} (hv : UnitState v) : 0 < mass v := by
  let _ := inhabited hv
  unfold mass
  exact_mod_cast (Fintype.card_pos (α:=Record v))

lemma p_density (u w : State) (h : r u = r w) : p0 u = p0 w := by
  funext i
  apply Complex.ofReal_injective
  simp only [p0,Complex.normSq_eq_conj_mul_self,density h]

def PhaseBlind (f : State → ℝ) : Prop := ∀ u w, p0 u = p0 w → f u = f w

lemma avg_chart (v : State) (f : State → ℝ) (h : PhaseBlind f) (b : Rows F8) :
    avg v (fun u => f (chart u b)) = avg v f := by
  have main {U : State → State} (m : MapRows U) (g : State → ℝ)
      (e : ∀ u w, r u = r w → g u = g w) : avg v (fun u => g (U u)) = avg v g := by
    apply Complex.ofReal_injective
    simp only [avg,Complex.ofReal_sum]
    exact invariant v m (fun u => (g u:ℂ)) (fun u w he => by rw [e u w he])
  cases b with
  | none => rfl
  | some t =>
    have e (u w : State) (hu : r u = r w) : r (rot u) = r (rot w) := by
      funext i j
      obtain ⟨a,rfl⟩ := rotMap.row.surjective i
      obtain ⟨x,rfl⟩ := (rotMap.label a).surjective j
      obtain ⟨s,_,hs⟩ := signed rotMap a x
      rw [hs,hs,hu]
    exact (main (shearMap t) (fun w => f (rot w)) (fun u w g =>
      h _ _ (p_density _ _ (e u w g)))).trans
      (main rotMap f (fun _ _ g => h _ _ (p_density _ _ g)))

lemma avg_rows (v : State) (f : State → ℝ) (h : PhaseBlind f) :
    avg v (fun u => ∑ b, f (chart u b)) = 9 * avg v f := by
  unfold avg
  rw [sum_comm]
  change ∑ b, avg v (fun u => f (chart u b)) = 9 * avg v f
  simp only [avg_chart v f h,sum_const,card_univ,Fintype.card_option,
    show Fintype.card F8=8 by decide +kernel,nsmul_eq_mul]
  norm_num

def m4 (v : State) (i j k l : F8) := avg v (fun w => p0 w i*p0 w j*p0 w k*p0 w l)

lemma prod_re (w : State) (a : Pent) :
    (mon w a a).re = p0 w a.i*p0 w a.j*p0 w a.k*p0 w a.l*p0 w a.m := by
  rw [mon,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  simp only [prod,map_mul,p0]

lemma to_five (v : State) (i j k l : F8) :
    m4 v i j k l = ∑ t, moment v ⟨i,j,k,l,t⟩ ⟨i,j,k,l,t⟩ := by
  simp only [m4,avg,moment,momentC,total,Complex.re_sum,prod_re]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [←mul_sum,show ∑ t, p0 (rep s) t = 1 from (facts s).unit,mul_one]

lemma m4_shift (v : State) (i j k l t : F8) :
    moment v ⟨i,j,k,l,t⟩ ⟨i,j,k,l,t⟩ =
    moment v ⟨i+t,j+t,k+t,l+t,0⟩ ⟨i+t,j+t,k+t,l+t,0⟩ := by
  rw [←Pent.shift v t]
  simp only [Pent.map,twice]

def diag (v : State) (i j k l : F8) := moment v ⟨i,j,k,l,0⟩ ⟨i,j,k,l,0⟩

lemma move_last {ι : Type} [Fintype ι] (v : State)
    (a b c d : ι → F8) (h : ∀ t : F8,
      ∑ i, diag v (a i+t) (b i+t) (c i+t) (d i+t) =
      ∑ i, diag v (a i) (b i) (c i) (d i)) :
    ∑ i, m4 v (a i) (b i) (c i) (d i) =
    8 * ∑ i, diag v (a i) (b i) (c i) (d i) := by
  simp only [to_five]
  rw [sum_comm]
  have e (t : F8) : ∑ i, moment v ⟨a i,b i,c i,d i,t⟩ ⟨a i,b i,c i,d i,t⟩ =
      ∑ i, diag v (a i) (b i) (c i) (d i) := by
    rw [←h t]
    exact sum_congr rfl fun i _ => m4_shift _ _ _ _ _ _
  simp only [e,sum_const,card_univ,show Fintype.card F8=8 by decide +kernel,
    nsmul_eq_mul,Nat.cast_ofNat]

lemma shift3 (v : State) :
    ∑ i, ∑ j, m4 v i i i j = 8 * ∑ i, ∑ j, diag v i i i j := by
  have e := move_last v (Prod.fst (α:=F8) (β:=F8)) Prod.fst Prod.fst Prod.snd (by
    intro t
    simp only [Fintype.sum_prod_type]
    simp_rw [Spread.shift t (diag v _ _ _)]
    rw [Spread.shift t (fun i => ∑ j, diag v i i i j)])
  simpa only [Fintype.sum_prod_type] using e

lemma shift22 (v : State) :
    ∑ i, ∑ j, m4 v i i j j = 8 * ∑ i, ∑ j, diag v i i j j := by
  have e := move_last v (Prod.fst (α:=F8) (β:=F8)) Prod.fst Prod.snd Prod.snd (by
    intro t
    simp only [Fintype.sum_prod_type]
    have g (k : F8) : ∑ j, diag v k k (j+t) (j+t) = ∑ j, diag v k k j j :=
      Spread.shift t (fun j => diag v k k j j)
    simp_rw [g]
    rw [Spread.shift t (fun i => ∑ j, diag v i i j j)])
  simpa only [Fintype.sum_prod_type] using e

lemma shift4 (v : State) :
    ∑ i, ∑ j, ∑ k, ∑ l, m4 v i j k l =
      8 * ∑ i, ∑ j, ∑ k, ∑ l, diag v i j k l := by
  have e := move_last v Quad.i Quad.j Quad.k Quad.l (by
    intro t
    simp only [Quad.expand]
    have m (i j : F8) : ∑ k, ∑ l, diag v i j (k+t) (l+t) = ∑ k, ∑ l, diag v i j k l := by
      simp_rw [Spread.shift t (diag v _ _ _)]
      rw [Spread.shift t (fun k => ∑ l, diag v i j k l)]
    have n (i : F8) : ∑ j, ∑ k, ∑ l, diag v i (j+t) k l = ∑ j, ∑ k, ∑ l, diag v i j k l :=
      Spread.shift t (fun j => ∑ k, ∑ l, diag v i j k l)
    simp_rw [m,n]
    rw [Spread.shift t (fun i => ∑ j, ∑ k, ∑ l, diag v i j k l)])
  simpa only [Quad.expand] using e

lemma shiftX (v : State) :
    ∑ i, ∑ j, ∑ k, m4 v i j k (i+j+k) =
      8 * ∑ i, ∑ j, ∑ k, diag v i j k (i+j+k) := by
  have e := move_last v (Prod.fst (α:=F8) (β:=F8 × F8)) (fun a => a.2.1)
    (fun a => a.2.2) (fun a => a.1+a.2.1+a.2.2) (by
      intro t
      simp only [Fintype.sum_prod_type]
      have m (i j : F8) : ∑ k, diag v (i+t) (j+t) (k+t) (i+j+k+t) =
          ∑ k, diag v (i+t) (j+t) k (i+t+(j+t)+k) := by
        rw [←Spread.shift t (fun k => diag v (i+t) (j+t) k (i+t+(j+t)+k))]
        simp only [add_add_add_comm i t j t,twice,add_zero,add_assoc (i+j)]
      have n (i : F8) : ∑ j, ∑ k, diag v i (j+t) k (i+(j+t)+k) =
          ∑ j, ∑ k, diag v i j k (i+j+k) :=
        Spread.shift t (fun j => ∑ k, diag v i j k (i+j+k))
      simp_rw [m,n]
      rw [Spread.shift t (fun i => ∑ j, ∑ k, diag v i j k (i+j+k))])
  simpa only [Fintype.sum_prod_type] using e

end Spread.Eight.Five
