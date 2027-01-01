import CoulombR12.PinRate.Dyads

/-! The speed and spatial factors cancel exactly, including the prescribed-force multiplier. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (pre free bridge bridgeScale bridgeReach spanR infR boundsR)
open RelativeDate (width scale)
open KeplerVolume (Sample)
open Coordinates.Range (Branch)
open Volume (paired tagged laws)
open FirstEquality (power power_plus power_le)
attribute [local irreducible] Density.move
variable {n : ℕ} {N T a c R p q Q v τ C d L M : ℝ} {z : PhasePoint} {u : RoughPin}
    {B : VlasovBackground} {F : FlowData a T} {A : Graph.Settings}
    {w : Coordinates.Range} {cal : Calibration B} {H : Full n}
    {br : Branch H} {j : TreeVolume.Ed br} {J : Set (Sym2 (Fin n))}
    {sh : Volume.Shell br} {Y : Set Sample} {K : ℝ≥0∞}
    {W : Returns.Weights} {S : Returns.Threshold W (Initial.law F.extended)}
    {U : Returns.Force T} {o : Bool}

open Returns.Chart (multiplier multiplier_pos)
open RelativeDate (Seen)
open OrdinaryCost (nearby)
open Returns (growth)
variable {cal₀ : Calibration F.base}
    (li : Light w F.base A n τ) (vp : 0 ≤ v)
    (off : ¬tagged J br j) (out : ¬paired br j)
    (ready : RelativeDate.Ready F S d (RelativeDate.factor F.toDensity) (2*R) (growth F.toDensity) τ n)
    (counted₁ : count n τ) (cap : R ≤ (n:ℝ))
    (cost : U.cost ≤ 1) (floorq : (n:ℝ)^(-(1:ℝ)) ≤ q)
    (hi : ∀ y ∈ Y, scale n y.2 ≤ R ∧ q ≤ scale n y.2 ∧
      Seen F.toDensity U o (nearby F S τ n) d q n y)

def price (N τ q : ℝ) (U : Returns.Force T) :=
  ENNReal.ofReal (2*unitBallVolumeR3*N^(3*τ) * q^2 * multiplier U q)

include li vp off out ready cost floorq hi counted₁ cap in
theorem integral (sh : Volume.Shell br) :
    (volume.prod (laws w cal₀ A v sh J j)) Y ≤ price n τ q U := by
  have np : 0 < (n:ℝ) := by linarith [li.nn]
  have qp := (Real.rpow_pos_of_pos np _).trans_le floorq
  let L := ENNReal.ofReal (2*unitBallVolumeR3*((n:ℝ)^τ)^2*q^2*multiplier U q)
  refine le_trans (layers _ np counted₁ (fun y e => (hi y e).1.trans cap) (K:=L) ?_) ?_
  · intro p Q pp bp
    rcases (box n p Q Y).eq_empty_or_nonempty with e|⟨y,h⟩
    · rw [e,measure_empty];exact bot_le
    have b : p ≤ 2*R := by
      have k : width n y.2 ≤ scale n y.2 := le_max_left ..
      linarith [h.2.1.1,(hi y h.1).1]
    have a := li.law (Y:=box n p Q Y) (cal:=cal₀) vp off out pp bp sh
      (fun _ m => ⟨(hi _ m.1).2.2.1,m.2.1.1,m.2.2.1⟩)
    have c := RelativeDate.upper (E:=box n p Q Y) (o:=o) ready cost pp b floorq
      ((hi _ h.1).2.1.trans h.2.2.2)
      (fun _ m => RelativeDate.seen (hi _ m.1).2.2 m.2.1.2 m.2.2.2)
    refine (a.trans (mul_le_mul_right c _)).trans_eq ?_
    unfold density L
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · unfold price L
    rw [FirstEquality.power,←ENNReal.ofReal_mul (by positivity),
      mul_comm (3:ℝ) τ,show τ*3=τ*((3:ℕ):ℝ) by norm_num,
      Real.rpow_mul_natCast np.le]
    apply le_of_eq
    congr 1
    ring

end
end CoulombR12.PinRate
