module

public import Spread.Determinism
public import Spread.Six
public import Spread.Entropy

/-! All three-qubit stabilizer states give 21 or 24 bits for these
nine measurements. This is a quantitative obstruction to a stabilizer
minimizer for the unrestricted problem. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset

section General
variable {K : Type} [Field K] [Fintype K] [System K] [DecidableEq K]
variable {v : Vec K} (hv : UnitState v) (hs : Stabilizer v)
include hv hs

lemma entropy_flat (a : Rows K) :
    entropy (prob v a) = -(Real.log (second (r v a)/dim K))/Real.log 2 := by
  have e (i : K) : -(prob v a i) * Real.log (prob v a i) =
      -(prob v a i) * Real.log (second (r v a)/dim K) := by
    by_cases h : prob v a i = 0
    · rw [h];ring
    rw [←flat_support hv hs h,mul_div_cancel_left₀ _ (dim_ne _)]
  simp only [entropy,e,←sum_mul,sum_neg_distrib,normalization hv,neg_mul,one_mul]

lemma large_orthogonal {a b : Rows K} (hab : a ≠ b) :
    second (r v a)^2 * second (r v b) ≤ dim K * second (r v a) := by
  let f (x : K) := r v a x ^ 2
  have ex : ∃ z, z ≠ 0 ∧ ∀ x y, commSign a x b y = c (z*y*x) := by
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact ⟨1,one_ne_zero,fun x y => by simp [commSign,disp,freq,mul_comm x y]⟩
    · exact ⟨1,one_ne_zero,fun x y => by simp [commSign,disp,freq]⟩
    rename_i t u
    refine ⟨t+u,fun h => hab (congrArg some (add_iff.mp h)),fun x y => ?_⟩
    simp only [commSign,freq,disp];congr 1;ring
  obtain ⟨z,hz,ez⟩ := ex
  have h (y : K) : second (r v a)^2 * (r v b y)^2 ≤ (walsh f (z*y))^2 := by
    rcases hs b y with g|g
    · rw [g,mul_zero];exact sq_nonneg _
    have e : walsh f (z*y) = second (r v a) := by
      apply sum_congr rfl
      intro x _
      rw [←ez]
      rcases hs a x with w|w
      · simp [f,w]
      rw [deterministic_comm hv w g,one_mul]
    rw [g,mul_one,e]
  have p := sum_le_sum (s:=univ) (fun y _ => h y)
  have w (x : K) : f x * f x = r v a x ^ 2 := by
    rcases hs a x with g|g <;> simp [f,g]
  have g := walsh_dot f f
  simp only [w,←sq] at g
  rw [←mul_sum,scale hz (fun x => (walsh f x)^2),g] at p
  exact p

end General

namespace Eight.Stab
open F8 Real

variable {v : State} (hv : UnitState v) (hs : Stabilizer v)
include hv hs

lemma some_large : ∃ a, 2 < second (r v a) := by
  classical
  by_contra! h
  have pick (i : F8) : ∃ x, deterministic v (some i) x ∧
      second (r v (some i)) ≤ 1 + if x=0 then 0 else 1 := by
    by_cases g : ∃ x, x ≠ (0:F8) ∧ deterministic v (some i) x
    · obtain ⟨x,hx,e⟩ := g
      exact ⟨x,e,by rw [ite_eq_right hx];linarith only [h (some i)]⟩
    refine ⟨0,by simp [deterministic,show weight v=1 from hv],?_⟩
    have y (x : F8) : (r v (some i) x)^2 = if x=0 then 1 else 0 := by
      by_cases x0 : x=0
      · simp [x0,show weight v=1 from hv]
      rw [ite_eq_right x0]
      exact (hs _ _).resolve_right fun w => g ⟨x,x0,w⟩
    simp [second,y]
  choose f d p using pick
  have e : ∀ a b, Six.ok a b (f a) (f b) :=
    fun a b => (Six.ok_iff _ _ _ _).mpr (deterministic_comm hv (d a) (d b))
  have q : ((univ.filter (fun a => f a ≠ 0)).card:ℝ) ≤ 5 := by
    exact_mod_cast Six.few f e
  have y := sum_le_sum (s:=univ) (fun i _ => p i)
  have d8 : (Fintype.card F8:ℝ) = 8 := dimension
  simp only [sum_add_distrib,←ite_not (f _ = 0),←sum_filter,
    sum_const,card_univ,nsmul_eq_mul,mul_one,d8] at y
  have u := purity8 hv
  rw [Fintype.sum_option] at u
  linarith only [q,y,u,h none]

lemma row_type (a : Rows F8) : second (r v a) = 1 ∨ second (r v a) = 2 ∨
    second (r v a) = 4 ∨ second (r v a) = 8 := by
  have e := det_supp hv hs a
  rw [show Fintype.card F8=8 by decide +kernel] at e
  have d : (detSet v a).card ∣ 8 := ⟨_,e.symm⟩
  have r : ∀ n : Fin 9, n.val ∣ 8 → n.val = 1 ∨ n.val = 2 ∨ n.val = 4 ∨ n.val = 8 :=
    by decide +kernel
  have g : (detSet v a).card ≤ 8 :=
    (card_le_univ _).trans_eq (show Fintype.card F8=8 by decide +kernel)
  rw [detSecond hs]
  exact_mod_cast r ⟨_,Nat.lt_succ_of_le g⟩ d

lemma row_cost (a : Rows F8) :
    (second (r v a) = 1 ∧ entropy (prob v a) = 3) ∨
    (second (r v a) = 2 ∧ entropy (prob v a) = 2) ∨
    (second (r v a) = 4 ∧ entropy (prob v a) = 1) ∨
    (second (r v a) = 8 ∧ entropy (prob v a) = 0) := by
  have l : log 8 = 3*log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num
  have m : log 4 = 2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  rw [entropy_flat hv hs,dimension]
  rcases row_type hv hs a with g|g|g|g <;>
    rw [g] <;> norm_num [log_div,l,m]

lemma unique_large {a : Rows F8} (ha : 2 < second (r v a)) {b : Rows F8} (hb : b ≠ a) :
    second (r v b) ≤ 2 := by
  have g := large_orthogonal hv hs hb.symm
  rw [dimension] at g
  rcases row_type hv hs a with u|u|u|u <;>
    rcases row_type hv hs b with w|w|w|w <;> rw [u,w] at g <;> norm_num at g <;> linarith

theorem classify {a : Rows F8} (ha : 2 < second (r v a)) :
    uncertainty v = 20 + (entropy (prob v a)+second (r v a)-4) := by
  have h : ∑ b, (entropy (prob v b)+second (r v b)-4) =
      entropy (prob v a)+second (r v a)-4 := by
    apply sum_eq_single_of_mem a (mem_univ _)
    intro b _ ne
    have e := unique_large hv hs ha ne
    rcases row_cost hv hs b with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> linarith
  rw [sum_sub_distrib,sum_add_distrib,purity8 hv,sum_const,card_univ,nsmul_eq_mul,
    spread_count] at h
  unfold uncertainty;linarith

theorem alternatives : uncertainty v = 21 ∨ uncertainty v = 24 := by
  obtain ⟨a,ha⟩ := some_large hv hs
  rw [classify hv hs ha]
  rcases row_cost hv hs a with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    rw [x,y] <;> norm_num <;> linarith

theorem lower : 21 ≤ uncertainty v := by
  rcases alternatives hv hs with h|h <;> linarith

end Eight.Stab
end Spread
