module

public import Spread.CheckEnt1
public import Spread.CheckWalsh3
public import Spread.CheckPower
public import Spread.FiveAssembly

/-! The five-copy power-sum inequality. The two Gram matrices
contain seventeen squared norms in total. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8
set_option maxRecDepth 80000
set_option maxHeartbeats 40000000
set_option Elab.async false


namespace OrderFive

def N : ℤ := 93841608960000000

def corrections : Relations := [
  (-1489738252211470650602949120,⟨e0,e1,e1,e7,e7⟩,⟨e0,e2,e2,e4,e4⟩),
  (154618245459260113704317169000,⟨e0,e2,e2,e3,e3⟩,⟨e0,e4,e4,e5,e5⟩),
  (-88731750477182743964366788545,⟨e2,e5,e7,e7,e7⟩,⟨e3,e3,e3,e4,e7⟩),
  (31502421775442513461007511275,⟨e1,e2,e3,e3,e3⟩,⟨e3,e4,e4,e4,e7⟩),
  (-57002557852419449914799998770,⟨e1,e5,e5,e6,e7⟩,⟨e2,e4,e6,e7,e7⟩),
  (383245806451273894784324405280,⟨e0,e2,e2,e4,e4⟩,⟨e0,e3,e3,e5,e5⟩),
  (-203897344246785179751723454500,⟨e1,e5,e5,e6,e7⟩,⟨e2,e2,e3,e5,e6⟩),
  (103095275097145018946986240770,⟨e1,e1,e1,e4,e5⟩,⟨e1,e2,e3,e3,e3⟩),
  (778296521859391518427178856,⟨e0,e0,e0,e0,e0⟩,⟨e1,e1,e2,e4,e6⟩),
  (1232394593025912430217119632,⟨e0,e0,e0,e0,e0⟩,⟨e0,e1,e1,e1,e1⟩),
  (-524422415365934771424430509330,⟨e0,e0,e2,e5,e7⟩,⟨e0,e1,e3,e4,e6⟩),
  (267074781846851582387293755090,⟨e0,e0,e2,e4,e6⟩,⟨e0,e1,e3,e5,e7⟩),
  (-17672508181984789242187570800,⟨e0,e1,e1,e1,e1⟩,⟨e1,e2,e3,e5,e5⟩),
  (-236608548931610587174625312220,⟨e0,e1,e3,e4,e6⟩,⟨e1,e1,e1,e4,e5⟩),
  (-210758164560106942525481355855,⟨e0,e0,e2,e5,e7⟩,⟨e1,e1,e1,e4,e5⟩),
  (-147687014012488027103331205680,⟨e0,e0,e0,e6,e6⟩,⟨e0,e1,e3,e4,e6⟩),
  (160677911902526636961752414520,⟨e0,e0,e0,e6,e6⟩,⟨e0,e0,e2,e5,e7⟩),
  (79722460302298410010726225440,⟨e0,e0,e0,e1,e1⟩,⟨e0,e1,e3,e5,e7⟩),
  (-52893566954212282380459370395,⟨e0,e0,e2,e4,e6⟩,⟨e2,e5,e7,e7,e7⟩),
  (-574879660425865520855943817650,⟨e0,e1,e3,e4,e6⟩,⟨e1,e5,e5,e6,e7⟩),
  (581581314649862551109326577730,⟨e0,e1,e3,e4,e6⟩,⟨e2,e4,e6,e7,e7⟩),
  (601991431357293849682963095960,⟨e0,e0,e2,e5,e7⟩,⟨e2,e4,e6,e7,e7⟩),
  (-166689630840903923605111760160,⟨e0,e1,e3,e4,e6⟩,⟨e0,e2,e2,e4,e4⟩),
  (177551173248017734549272002400,⟨e0,e1,e3,e5,e7⟩,⟨e1,e2,e2,e6,e7⟩),
  (-81864503360911863734489487360,⟨e0,e1,e3,e4,e6⟩,⟨e1,e2,e3,e3,e3⟩),
  (151796654606322866817137809920,⟨e2,e2,e3,e4,e7⟩,⟨e0,e1,e3,e5,e7⟩),
  (-13880205868828710169408459920,⟨e2,e2,e3,e4,e7⟩,⟨e0,e0,e2,e4,e6⟩),
  (-11620899699493069686047398920,⟨e2,e2,e3,e4,e7⟩,⟨e0,e0,e0,e1,e1⟩),
  (-257292438565373894528472528,⟨e0,e0,e0,e0,e0⟩,⟨e0,e1,e3,e5,e7⟩),
  (1843288087959996727605704280,⟨e0,e0,e0,e0,e0⟩,⟨e0,e0,e2,e4,e6⟩),
  (-26382652838134776778409810160,⟨e1,e1,e2,e4,e6⟩,⟨e0,e0,e0,e1,e1⟩)]


def target : Pack :=
  ((((p3.times 31817357).diff (p4.times 5263746)).plus
    (p5.times 312759)).diff (pc.times 713284239)).times N

def rhs : Pack :=
  ((gramCode 71 EG0.polys EG0.factors).plus (gramCode 67 EG1.polys EG1.factors)).plus
    (weighted corrections)

theorem agree : (target.diff rhs).passes = true := by
  unfold target rhs
  rw [p3_exact,p4_exact,p5_exact,pc_exact,EG0.gram_exact,EG1.gram_exact]
  simp only [corrections,weighted,
    eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7,
    eq8,eq9,eq10,eq11,eq12,eq13,eq14,eq15,
    eq16,eq17,eq18,eq19,eq20,eq21,eq22,eq23,
    eq24,eq25,eq26,eq27,eq28,eq29,eq30]
  decide +kernel

def slack (v : State) :=
  31817357 * powerSum v 3 - 5263746 * powerSum v 4 + 312759 * powerSum v 5 - 713284239

lemma target_sound (v : State) :
    Pack.Sound (indexValue v) target ((N:ℝ) * (mass v * slack v)) := by
  apply (((((p3_sound v).mul 31817357).sub ((p4_sound v).mul 5263746)).add
    ((p5_sound v).mul 312759)).sub ((pc_sound v).mul 713284239) |>.mul N).congr
  simp only [slack,Int.cast_ofNat];ring

theorem identity (v : State) :
    (N:ℝ) * (mass v * slack v) =
      gramVal 71 EG0.polys EG0.factors v + gramVal 67 EG1.polys EG1.factors v := by
  have g := ((gram_sound 71 EG0.polys EG0.factors v).add (gram_sound 67 EG1.polys EG1.factors v)).add
    (weighted_sound corrections v)
  have h := ((target_sound v).sub g).finish agree
  linarith only [h]

theorem inequality {v : State} (hv : UnitState v) :
    713284239 ≤
      31817357 * powerSum v 3 - 5263746 * powerSum v 4 + 312759 * powerSum v 5 := by
  have q := add_nonneg (gram_pos 71 EG0.polys EG0.factors v)
    (gram_pos 67 EG1.polys EG1.factors v)
  rw [←identity] at q
  have t := nonneg_of_mul_nonneg_right q (show (0:ℝ)<N by norm_num [N])
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right t (mass_pos hv))

end OrderFive

end Spread.Eight.Five
