module

public import Spread.KernelTable

/-! The affine group acts on the ordered quadruples. It preserves
the coefficient and normalizes the two labels to (0,0), (0,1) or (1,0). -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Quad
open F8 Finset

lemma translate (u x i j : F8) : u*i+x+(u*j+x) = u*(i+j) := by
  rw [add_add_add_comm,twice,add_zero,mul_add]

lemma sig_aff (u x : F8) (a : Quad) : σ (aff u x a) = u*σ a := by
  unfold σ aff
  dsimp
  rw [add_assoc (_+_) _ _,translate,translate,←mul_add,←add_assoc]

lemma tau_aff (u x : F8) (a : Quad) :
    τ (aff u x a) = u^2*τ a + u*x*σ a := by
  have t (b : Quad) : τ b = b.i*b.j+b.k*b.l+(b.i+b.j)*(b.k+b.l) := by
    unfold τ;ring
  simp only [t,aff,translate]
  calc
    _ = u^2*(a.i*a.j+a.k*a.l+(a.i+a.j)*(a.k+a.l)) + u*x*σ a + (x*x+x*x) := by
      unfold σ; ring
    _ = _ := by rw [twice,add_zero]

lemma block_aff (a b : Quad) {u : F8} (hu : u ≠ 0) (x : F8) :
    block (aff u x a) (aff u x b) ↔ block a b := by
  rw [block,block,sig_aff,sig_aff,tau_aff,tau_aff,mul_right_inj' hu]
  by_cases h : σ a = σ b
  · rw [h,add_left_inj,mul_right_inj' (pow_ne_zero 2 hu)]
  simp [h]

lemma raw_aff (a b : Quad) {u : F8} (hu : u ≠ 0) (x : F8) :
    rawKernel (aff u x a) (aff u x b) = rawKernel a b := by
  have h : aff u x a = aff u x b ↔ a = b := by
    cases a; cases b; simp [aff,hu]
  simp only [rawKernel,localPart,finitePart,tag_congr h,tag_congr (block_aff a b hu x),
    sig_aff,mul_eq_zero,hu,false_or]
  simp only [flat,delta,aff,translate,add_left_inj,mul_right_inj' hu]
  congr 15

lemma flat_values {a : Quad} (h : flat a) : σ a = 0 ∧ τ a = 0 := by
  obtain ⟨i,j,k⟩ := h
  simp [σ,τ,i,j,k]

lemma raw_off {a b : Quad} (h : ¬block a b) : rawKernel a b = 0 := by
  have g : ¬(flat a ∧ flat b) := by
    intro q
    obtain ⟨s,t⟩ := flat_values q.1
    obtain ⟨u,v⟩ := flat_values q.2
    exact h ⟨s.trans u.symm,t.trans v.symm⟩
  have z : a ≠ b := by rintro rfl; exact h ⟨rfl,rfl⟩
  simp [rawKernel,localPart,tag,h,g,z]

lemma pm_as_list (f : Quad → ℤ) (a : Quad) :
    pm f a = ((orbit a).map f).sum := by
  simp only [pm,orbit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]

set_option maxHeartbeats 1800000 in
lemma pm_zero (f : Quad → ℤ) (a : Quad)
    (h : ∀ b, σ b = σ a → τ b = τ a → f b = 0) : pm f a = 0 := by
  rw [pm_as_list]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  apply h <;> simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [σ,τ] <;> ring

lemma avg_off {a b : Quad} (h : ¬block a b) : avg rawKernel a b = 0 := by
  refine pm_zero _ a fun x xs xt => pm_zero _ b fun y ys yt => raw_off ?_
  simpa [block,xs,ys,xt,yt] using h

lemma avg_aff (a b : Quad) {u : F8} (hu : u ≠ 0) (x : F8) :
    avg rawKernel (aff u x a) (aff u x b) = avg rawKernel a b := by
  have e (f : Quad → ℤ) (p : Quad) :
      pm f (aff u x p) = pm (fun y => f (aff u x y)) p := by rfl
  unfold avg
  simp_rw [e,raw_aff _ _ hu]

lemma normalize (s t : F8) : ∃ u x : F8, u ≠ 0 ∧ normal (u*s) (u^2*t+u*x*s) := by
  by_cases h : s = 0
  · subst s
    by_cases g : t = 0
    · exact ⟨1,0,one_ne_zero,Or.inl (by simp [g])⟩
    have ex : ∀ z : F8, z ≠ 0 → ∃ u : F8, u ≠ 0 ∧ u^2*z = 1 := by decide +kernel
    obtain ⟨u,hu,e⟩ := ex t g
    exact ⟨u,0,hu,Or.inr (Or.inl (by simp [e]))⟩
  refine ⟨s⁻¹,s⁻¹^2*t,inv_ne_zero h,Or.inr (Or.inr ⟨inv_mul_cancel₀ h,?_⟩)⟩
  rw [mul_right_comm,inv_mul_cancel₀ h,one_mul,twice]

theorem avg_zero (a b : Quad) : avg rawKernel a b = 0 := by
  by_cases h : block a b
  · obtain ⟨u,x,hu,hx⟩ := normalize (σ a) (τ a)
    rw [←avg_aff a b hu x]
    refine normal_zero ((block_aff a b hu x).mpr h) ?_
    rwa [sig_aff,tau_aff]
  exact avg_off h

theorem evaluate_zero (v : State) : evZ v rawKernel = 0 := by
  have h := ev_avg v rawKernel
  simp only [evZ,ev,avg_zero,Int.cast_zero,mul_zero,sum_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end Spread.Eight.Quad
