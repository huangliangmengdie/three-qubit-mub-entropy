module

public import Spread.FourthMoment

/-! Every unitary in the coordinate symmetry argument permutes the
outcome probabilities. The signed Pauli coordinates of a transformed
basis vector identify the unique new outcome label. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8 Finset

variable {U : State → State}

lemma signed (m : MapRows U) (b : Rows F8) (x : F8) :
    ∃ s : ℝ, s^2=1 ∧ ∀ u, r (U u) (m.row b) (m.label b x) = s*r u b x := by
  obtain ⟨s,hs,e⟩ := m.action b x
  refine ⟨s,hs,fun u => ?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,←expect,←expect,←m.iso u (op b x u)]
  simp only [pair,e,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma known (b : Rows F8) (j i : F8) :
    prob (ket b j) b i = if i=j then 1 else 0 := by
  rw [prob,orthonormal]
  split <;> simp

lemma basis_r (b : Rows F8) (j x : F8) : r (ket b j) b x = c (j*x) := by
  simp [bias,walsh,known,mul_comm x]

lemma signs_determine {u : State} (hu : UnitState u) (b : Rows F8)
    (h : ∀ x, r u b x ^ 2 = 1) : ∃ i, ∀ x, r u b x = c (i*x) := by
  have e : ∃ i, prob u b i ≠ 0 := by
    by_contra! g
    have t := normalization hu b
    simp [g] at t
  obtain ⟨i,hi⟩ := e
  refine ⟨i,fun x => ?_⟩
  have p (j : F8) : (r u b x - c (x*j))^2 * prob u b j =
      2*prob u b j - (2*r u b x)*(c (x*j)*prob u b j) := by
    rw [sub_sq,h,c_sq];ring
  have k : ∑ j, (r u b x - c (x*j))^2 * prob u b j = 0 := by
    simp only [p,sum_sub_distrib,←mul_sum,normalization hu]
    change 2*1-2*r u b x*walsh (prob u b) x=0
    rw [←bias, mul_assoc,←sq,h];ring
  have z := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg
    (sq_nonneg (r u b x - c (x*j))) (Complex.normSq_nonneg _))).mp k i (mem_univ i)
  have t := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_right hi))
  rw [mul_comm i x];exact t

lemma outcome (m : MapRows U) (b : Rows F8) (j : F8) :
    ∃ i, ∀ w, prob (U w) (m.row b) i = prob w b j := by
  have h (x : F8) : r (U (ket b j)) (m.row b) x ^ 2 = 1 := by
    obtain ⟨y,rfl⟩ := (m.label b).surjective x
    obtain ⟨s,hs,e⟩ := signed m b y
    rw [e,mul_pow,hs,basis_r,c_sq,one_mul]
  obtain ⟨i,hi⟩ := signs_determine ((m.preserves_weight (ket b j)).trans (ket_unit _ _)) _ h
  refine ⟨i,fun w => ?_⟩
  apply mul_left_cancel₀ (dim_ne F8)
  rw [←inverse,←inverse,walsh,walsh,←Equiv.sum_comp (m.label b)]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨s,hs,g⟩ := signed m b x
  rw [←hi,g,g,basis_r,mul_mul_mul_comm,←sq,hs,one_mul]

theorem keep_power (m : MapRows U) (w : State) (k : ℕ) :
    powerSum (U w) k = powerSum w k := by
  unfold powerSum
  rw [←Equiv.sum_comp m.row]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  choose f hf using outcome m b
  have g : Function.Injective f := by
    intro i j h
    have p := hf i (ket b i)
    rw [h,hf,known,known] at p
    by_contra ne
    simp [Ne.symm ne] at p
  have e : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr ⟨g,rfl⟩
  rw [←Equiv.sum_comp (Equiv.ofBijective f e)]
  exact sum_congr rfl fun j _ => congrArg (·^k) (hf j w)

end Spread.Eight.Five
