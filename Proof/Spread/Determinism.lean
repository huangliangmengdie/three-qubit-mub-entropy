module

public import Spread.Commutation

/-! Stabilizers in Pauli coordinates. A normalized vector with the
stabilizer property has d-1 nonidentity deterministic Pauli observables.
They commute, and its probability profile in every row is flat on its
support. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
variable {K : Type} [Field K] [Fintype K] [System K] [DecidableEq K]

def Stabilizer (v : Vec K) : Prop :=
  ∀ b x, r v b x ^ 2 = 0 ∨ r v b x ^ 2 = 1

def deterministic (v : Vec K) (b : Rows K) (x : K) := r v b x ^ 2 = 1

lemma prob_nonneg (v : Vec K) (b : Rows K) (i : K) : 0 ≤ prob v b i :=
  Complex.normSq_nonneg _

lemma r_variance {v : Vec K} (hv : UnitState v) (a : Rows K) (x : K) :
    ∑ i, prob v a i * (c (x*i) - r v a x)^2 = 1 - r v a x^2 := by
  have e (i) : prob v a i * (c (x*i) - r v a x)^2 =
      prob v a i - 2 * r v a x * (c (x*i)*prob v a i) +
      prob v a i * r v a x^2 := by
    rw [sub_sq,c_sq];ring
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,normalization hv]
  rw [bias,walsh];ring

lemma r_le {v : Vec K} (hv : UnitState v) (a : Rows K) (x : K) :
    r v a x^2 ≤ 1 := by
  rw [←sub_nonneg,←r_variance hv]
  exact sum_nonneg fun i _ => mul_nonneg (prob_nonneg _ _ _) (sq_nonneg _)

lemma sign_on_support {v : Vec K} (hv : UnitState v) {a : Rows K} {x i : K}
    (hx : deterministic v a x) (hi : prob v a i ≠ 0) :
    c (x*i) = r v a x := by
  have e := r_variance hv a x
  rw [show r v a x^2=1 from hx,sub_self] at e
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg
    (prob_nonneg v a j) (sq_nonneg (c (x*j) - r v a x)))).mp e i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hi))

lemma deterministic_comm {v : Vec K} (hv : UnitState v) {a b : Rows K} {x y : K}
    (hx : deterministic v a x) (hy : deterministic v b y) :
    commSign a x b y = 1 := by
  let f := fun d i => r v d i ^ 2 - commSign a x d i * r v d i ^ 2
  have g (d i) : 0 ≤ f d i := by
    unfold f
    rcases sq_eq_one_iff.mp (comm_square a d x i) with h|h
    · simp [h]
    rw [h];nlinarith only [sq_nonneg (r v d i)]
  have e : ∑ d, ∑ i, f d i = 0 := by
    simp only [f,sum_sub_distrib,signed_square hv,pauli_square hv,
      show r v a x ^ 2=1 from hx]
    ring
  have u := (sum_eq_zero_iff_of_nonneg (fun d _ =>
    sum_nonneg fun i _ => g d i)).mp e b (mem_univ _)
  have m := (sum_eq_zero_iff_of_nonneg (fun i _ => g b i)).mp u y (mem_univ _)
  unfold f at m
  rw [show r v b y^2=1 from hy,mul_one] at m
  exact (sub_eq_zero.mp m).symm

lemma flat_support {v : Vec K} (hv : UnitState v) (hs : Stabilizer v)
    {a : Rows K} {i : K} (hi : prob v a i ≠ 0) :
    dim K * prob v a i = second (r v a) := by
  rw [←inverse,walsh,second]
  refine sum_congr rfl fun x _ => ?_
  rcases hs a x with h|h
  · simp [sq_eq_zero_iff.mp h]
  rw [mul_comm i x,sign_on_support hv h hi,sq]

open Classical in
def detSet (v : Vec K) (a : Rows K) := univ.filter (deterministic v a)

open Classical in
def supp (v : Vec K) (a : Rows K) := univ.filter fun i => prob v a i ≠ 0

omit [DecidableEq K] in
lemma detSecond {v : Vec K} (hs : Stabilizer v) (a : Rows K) :
    second (r v a) = ((detSet v a).card:ℝ) := by
  classical
  have e (x : K) : r v a x^2 = if deterministic v a x then (1:ℝ) else 0 := by
    rcases hs a x with h|h <;> simp [deterministic,h]
  simp only [second,e,detSet,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma det_supp {v : Vec K} (hv : UnitState v) (hs : Stabilizer v) (a : Rows K) :
    (detSet v a).card * (supp v a).card = Fintype.card K := by
  classical
  have e (i : K) : dim K * prob v a i =
      if prob v a i ≠ 0 then ((detSet v a).card:ℝ) else 0 := by
    by_cases h : prob v a i = 0
    · simp [h]
    rw [ite_eq_left h,flat_support hv hs h,detSecond hs]
  have p := sum_congr (s₁:=(univ : Finset K)) rfl (fun i _ => e i)
  simp only [←mul_sum,normalization hv,mul_one,←sum_filter,sum_const,
    nsmul_eq_mul] at p
  rw [mul_comm]
  unfold supp
  unfold dim at p
  exact_mod_cast p.symm

theorem det_count {v : Vec K} (hv : UnitState v) (hs : Stabilizer v) :
    (∑ a, ((detSet v a).card:ℝ)) - ((Fintype.card (Rows K)):ℝ) = dim K - 1 := by
  simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,detSecond hs] using
    purity hv

end Spread
