module

public import Spread.PreservePower

/-! A finite averaging device for order-five moments. We never need the
order or a presentation of the Clifford group. Signed Pauli coordinates
give a finite invariant set of rays with the same two target values. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8 Finset
open scoped ComplexConjugate

structure Same (v w : State) : Prop where
  unit : UnitState w
  keepD : D w = D v
  keepG : G w = G v
  keepP : ∀ k, powerSum w k = powerSum v k
  finite : ∀ b x, ∃ a y, r w b x ^ 2 = r v a y ^ 2

abbrev Record (v : State) :=
  {s : Rows F8 → F8 → ℝ // ∃ w : State, Same v w ∧ r w = s}

variable {v : State}

def rep (s : Record v) : State := s.property.choose
lemma facts (s : Record v) : Same v (rep s) := s.property.choose_spec.1
lemma record (s : Record v) : r (rep s) = s.val := s.property.choose_spec.2

lemma inhabited (hv : UnitState v) : Nonempty (Record v) :=
  ⟨⟨r v,v,⟨hv,rfl,rfl,fun _ => rfl,fun b x => ⟨b,x,rfl⟩⟩,rfl⟩⟩

def value (v : State) (t : Rows F8 × F8 × Bool) : ℝ :=
    if t.2.2 then r v t.1 t.2.1 else -r v t.1 t.2.1

lemma encodable (s : Record v) (b : Rows F8) (x : F8) :
    ∃ t : Rows F8 × F8 × Bool, s.val b x = value v t := by
  rw [←record s]
  obtain ⟨a,y,h⟩ := (facts s).finite b x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨(a,y,true),e⟩
  exact ⟨(a,y,false),e⟩

instance (v : State) : Fintype (Record v) := by
  have : Finite (Record v) := by
    let f (s : Record v) (b : Rows F8) (x : F8) := (encodable s b x).choose
    refine Finite.of_injective f fun a b h => ?_
    apply Subtype.ext
    funext i j
    rw [(encodable a i j).choose_spec,(encodable b i j).choose_spec]
    exact congrArg (value v) (congrFun (congrFun h i) j)
  exact Fintype.ofFinite _

variable {U : State → State}

lemma map_DG (m : MapRows U) {w : State} (h : UnitState w) :
    D (U w) = D w ∧ G (U w) = G w := by
  have g : UnitState (U w) := (m.preserves_weight w).trans h
  constructor
  · apply mul_left_cancel₀ (dim_ne F8)
    rw [variance_flows g,variance_flows h,←Equiv.sum_comp m.row]
    exact congrArg (2*·) (sum_congr rfl fun i _ => (m.covariant w i).1)
  apply mul_left_cancel₀ (dim_ne F8)
  rw [magic_flows g,magic_flows h,←Equiv.sum_comp m.row]
  exact congrArg (2*·) (sum_congr rfl fun i _ => (m.covariant w i).2)

lemma map_same (m : MapRows U) {w : State} (h : Same v w) : Same v (U w) := by
  refine ⟨(m.preserves_weight w).trans h.unit,(map_DG m h.unit).1.trans h.keepD,
    (map_DG m h.unit).2.trans h.keepG,
    fun k => (keep_power m w k).trans (h.keepP k),?_⟩
  intro b x
  obtain ⟨i,rfl⟩ := m.row.surjective b
  obtain ⟨j,rfl⟩ := (m.label i).surjective x
  obtain ⟨s,hs,e⟩ := signed m i j
  rw [e,mul_pow,hs,one_mul]
  exact h.finite i j

def act (m : MapRows U) (s : Record v) : Record v :=
  ⟨r (U (rep s)),U (rep s),map_same m (facts s),rfl⟩

lemma permutes (m : MapRows U) :
    Function.Bijective (act (v:=v) m) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro s t h
  apply Subtype.ext
  rw [←record s,←record t]
  funext i j
  obtain ⟨a,ha,e⟩ := signed m i j
  have k : r (U (rep s)) (m.row i) (m.label i j) =
      r (U (rep t)) (m.row i) (m.label i j) :=
    congrFun (congrFun (congrArg Subtype.val h) _) _
  rw [e,e] at k
  exact mul_left_cancel₀ (by intro h0;rw [h0] at ha;norm_num at ha) k

lemma density {u w : State} (h : r u = r w) (i j : F8) :
    conj (u i) * u j = conj (w i) * w j := by
  have f (x : State) :
     frameSum (fun b y => (r x b y:ℂ) * pair (ket none j) (op b y (ket none i))) =
       (dim F8:ℂ) * (conj (x i) * x j) := by
    have a : pair x (ket none i) = conj (x i) := by simp [pair,ket]
    simp_rw [←expect]
    rw [pauli_frame,a,amplitude,chart,mul_assoc]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (dim_ne F8))
  rw [←f,←f,h]

def total (v : State) (f : State → ℂ) : ℂ := ∑ s : Record v, f (rep s)

lemma invariant (v : State) (m : MapRows U) (f : State → ℂ)
    (hf : ∀ u w, r u = r w → f u = f w) :
    total v (fun w => f (U w)) = total v f := by
  refine Fintype.sum_bijective (act (v:=v) m) (permutes m)
    (fun s => f (U (rep s))) (fun s => f (rep s)) fun s => ?_
  exact hf _ _ (record (act m s)).symm

lemma total_sum {ι : Type} [Fintype ι] (v : State) (f : ι → State → ℂ) :
    total v (fun u => ∑ i, f i u) = ∑ i, total v (f i) := sum_comm
lemma total_mul (v : State) (c : ℂ) (f : State → ℂ) :
    total v (fun u => c*f u) = c * total v f := (mul_sum _ _ _).symm

end Spread.Eight.Five
