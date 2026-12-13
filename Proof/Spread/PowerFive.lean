module

public import Spread.FiveRelations

/-! Fifth-moment coordinates for the Shannon minorant. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open Pent F8 Finset
open Pack (Sound sum8 sound8)

theorem average_moment (v : State) (k : ℕ) :
    mass v * powerSum v k = 8^(k-1) * (9 * avg v (fun u => pmom u k)) := by
  have e := avg_fixed v (fun w => powerSum w k) (powerSum v k) (fun s => (facts s).keepP k)
  rw [←e]
  simp only [powerSum_eq]
  rw [avg_mul _ _ (fun u => ∑ b, pmom (chart u b) k)]
  rw [avg_rows _ (fun u => pmom u k) (by intro u w h;simp only [pmom,h])]

lemma mass_value (v : State) :
    mass v = 8 * ∑ i, ∑ j, ∑ k, ∑ l, diag v i j k l := by
  have h := avg_fixed v in4 1 (fun s => by
    rw [in4_form,show weight (rep s) = 1 from (facts s).unit,one_pow])
  rw [mul_one] at h
  rw [←h,←shift4]
  unfold in4
  simp only [avg_sum,m4]

lemma cube_value (v : State) :
    mass v * powerSum v 3 = 4608 * ∑ i, ∑ j, diag v i i i j := by
  have e : avg v (fun u => pmom u 3) = avg v in3 := sum_congr rfl fun s _ => by
    rw [in3_form,show weight (rep s) = 1 from (facts s).unit,mul_one]
  have i : avg v in3 = 8 * ∑ x, ∑ y, diag v x x x y := by
    unfold in3
    simp only [avg_sum,←shift3,m4]
  rw [average_moment,e,i]
  norm_num;ring

lemma fourth_value (v : State) :
    mass v * powerSum v 4 = 36864 * ∑ i, diag v i i i i := by
  have e : avg v (fun u => pmom u 4) = ∑ i, m4 v i i i i := by
    simp only [pmom,avg_sum,m4,pow_succ,pow_zero,one_mul]
  have h := move_last v id id id id (fun t =>
    Spread.shift t (fun i => diag v i i i i))
  simp only [id_eq] at h
  rw [average_moment,e,h]
  norm_num;ring

lemma fifth_value (v : State) :
    mass v * powerSum v 5 = 294912 * diag v 0 0 0 0 := by
  have e (i : F8) : avg v (fun u => p0 u i ^ 5) = diag v 0 0 0 0 := by
    have h := m4_shift v i i i i i
    simp only [twice,moment,momentC,total,Complex.re_sum,prod_re] at h
    simpa only [avg,diag,moment,momentC,total,Complex.re_sum,prod_re,pow_succ,pow_zero,one_mul]
      using h
  rw [average_moment]
  simp only [pmom,avg_sum,e,sum_const,card_univ,nsmul_eq_mul,show Fintype.card F8=8 by decide +kernel]
  norm_num;ring

def pc := (sum8 fun i => sum8 fun j => sum8 fun k => sum8 fun l => dg i j k l).times 8
def p3 := (sum8 fun i => sum8 fun j => dg i i i j).times 4608
def p4 := (sum8 fun i => dg i i i i).times 36864
def p5 := (dg 0 0 0 0).times 294912

lemma pc_sound (v : State) : Sound (indexValue v) pc (mass v) := by
  rw [mass_value]
  apply ((sound8 fun i => sound8 fun j => sound8 fun k => sound8 fun l =>
    dg_sound v i j k l).mul 8).congr
  norm_num
lemma p3_sound (v : State) : Sound (indexValue v) p3 (mass v * powerSum v 3) := by
  rw [cube_value]
  apply ((sound8 fun i => sound8 fun j => dg_sound v i i i j).mul 4608).congr
  norm_num
lemma p4_sound (v : State) : Sound (indexValue v) p4 (mass v * powerSum v 4) := by
  rw [fourth_value]
  apply ((sound8 fun i => dg_sound v i i i i).mul 36864).congr
  norm_num
lemma p5_sound (v : State) : Sound (indexValue v) p5 (mass v * powerSum v 5) := by
  rw [fifth_value]
  apply ((dg_sound v 0 0 0 0).mul 294912).congr
  norm_num

end Spread.Eight.Five
