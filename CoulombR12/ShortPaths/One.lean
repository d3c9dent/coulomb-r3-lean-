import CoulombR12.ShortPaths.Guard

/-! Both symmetric edge events admit uniform bounds after freezing any one path vertex, including vertices outside the launch support. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open FanDetails

structure Grid (b : ℝ) {ι : Type} [Fintype ι] (Q : ι → ℝ) : Prop where
  valid : ∀ i, Q i ∈ Icc (Real.sqrt b) 1
  reach : ∀ u ∈ Icc (Real.sqrt b) 1, ∃ i, Q i/2 < u ∧ u ≤ Q i
  budget : (∑ i, b^3/Q i) ≤ 3*(b^2*Real.sqrt b)

def unit (B : IntervalBackground) (R : ℝ) := 2 * unitCost B R
def first (B : IntervalBackground) (R : ℝ) := 3 * shortCost B R

theorem costs (B : IntervalBackground) (rn : 0 ≤ R) :
    0 ≤ unit B R ∧ 0 ≤ first B R := by
  refine ⟨mul_nonneg (by norm_num) (unitCost_nn B rn),?_⟩
  have := B.hCf
  unfold first shortCost
  positivity

theorem one [Fintype ι] (hs : s ∈ Icc 0 B.T) (hb : 0 < b) (hb1 : b ≤ 1)
    (hR : B.C0 + B.Emax ≤ R) (x : Track s b R X) (y : Track s b R Y)
    (hz : Z = X ∨ Z = Y ∨ ∃ z, Z = free B z) (g : Grid b Q) :
    (Initial.law B).real {z | met s b R Z (free B z)} ≤ unit B R*b^2 ∧
    (Initial.law B).real {z | light B s b R Q Z (free B z)} ≤ first B R*b^2*Real.sqrt b := by
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  obtain ⟨u,f⟩ := costs B rn
  by_cases guard : guardSpeed s R Z
  · have d := track hs hb hR x y hz guard
    constructor
    · rw [localized]
      have a : Real.sqrt b ≤ 1 := by simpa using Real.sqrt_le_sqrt hb1
      refine le_trans (estimate hs.2 hR d hb zero_lt_one le_rfl a ?_) ?_
      · rintro z ⟨⟨_,_,⟨t,ht,h⟩⟩,w⟩
        exact ⟨w,t,ht,min_le_left ..,h⟩
      have c := unitCost_nn B rn
      calc
        _ ≤ unitCost B R*b^2*(1+1^2) := by gcongr
        _ = _ := by unfold unit; ring
    · refine le_trans (measureReal_mono ?_) ((small_open hs.2 hR d hb hb1 Q g.valid g.reach).trans ?_)
      · exact fun _ h => ⟨h.1.2.2,h.2⟩
      have c : 0 ≤ shortCost B R := by unfold first at f;linarith
      exact (mul_le_mul_of_nonneg_left g.budget c).trans_eq (by unfold first; ring)
  · have a : {z | met s b R Z (free B z)} = ∅ := eq_empty_of_forall_notMem fun _ h => guard h.1
    have d : {z | light B s b R Q Z (free B z)} = ∅ :=
      eq_empty_of_forall_notMem fun _ h => guard h.1.1
    rw [a,d,measureReal_empty]
    constructor <;> positivity

end
end CoulombR12.ShortPaths
