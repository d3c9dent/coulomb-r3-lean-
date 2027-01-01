import CoulombR12.PinRate.Bound
import CoulombR12.Exceptional.Compact

/-! The return sets are closed, including projection of the time of the distant visit. -/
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

open DatedForce (data launch phases arrange)
open Returns.Chart (gap)

lemma datum (P : Density T) (U : Returns.Force T) (o : Bool) :
    Continuous (data P U o) := by
  have h : Continuous (phases o) := by
    have g : Continuous (fun x : Sample => (x.1,x.1+(pre x.2).2)) :=
      continuous_fst.prodMk (continuous_fst.add (TreeVolume.pre_cont.comp continuous_snd).snd)
    cases o
    · exact g
    exact g.snd.prodMk g.fst
  have s : Continuous (fun x : Sample => KeplerVolume.clock T x.2.1) :=
    continuous_const.min (continuous_snd.fst.max continuous_const)
  exact (U.continuous_go P s continuous_const h.fst).prodMk
    (P.move_cont s continuous_const h.snd)

lemma closed_launch (F : FlowData a T) (S : Returns.Threshold W (Initial.law F.extended))
    (τ : ℝ) (n : ℕ) : IsClosed (nearby F S τ n) := by
  exact Exceptional.project (E:={y : PhasePoint × PhasePoint | dist y.1 y.2 ≤ (n:ℝ)^(-τ)})
    (Initial.inner_compact F S n) (isClosed_le (continuous_fst.dist continuous_snd) continuous_const)

lemma closed_seen (F : FlowData a T) (S : Returns.Threshold W (Initial.law F.extended))
    (U : Returns.Force T) (o : Bool) (d τ q : ℝ) (n : ℕ) :
    IsClosed {x | Seen F.toDensity U o (nearby F S τ n) d q n x} := by
  have c := datum F.toDensity U o
  let E : Set (Sample × ℝ) := {y | d ≤ |y.2 - (|y.1.2.1|)| ∧
    gap F.toDensity U 0 (data F.toDensity U o y.1) y.2 ≤ q}
  have h : IsClosed E :=
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst.snd.fst.abs).abs).inter
      (isClosed_le ((U.continuous_go F.toDensity continuous_const continuous_snd
        (c.fst.comp continuous_fst)).fst.dist
          (((0 : Returns.Force T).continuous_go F.toDensity continuous_const continuous_snd
            (c.snd.comp continuous_fst)).fst)) continuous_const)
  have l := closed_launch F S τ n
  have p : Continuous (fun y : Sample => scale n y.2) := by
    unfold scale RelativeDate.width pre; fun_prop
  exact (isClosed_le continuous_const continuous_snd.fst).inter
    ((isClosed_le continuous_snd.fst.abs continuous_const).inter
      ((isClosed_le continuous_const p).inter ((l.preimage c.fst).inter
        ((l.preimage c.snd).inter (Exceptional.project isCompact_Icc h)))))

lemma closed (F : FlowData a T) (S : Returns.Threshold W (Initial.law F.extended))
    (U : Returns.Force T) (o : Bool) (d R τ q : ℝ) (n : ℕ) :
    IsClosed (region F S U o d R τ q n) := by
  have p : Continuous (fun y : Sample => scale n y.2) := by
    unfold scale RelativeDate.width pre; fun_prop
  exact (isClosed_closedBall.prod (isClosed_le continuous_snd.snd.norm continuous_const)).union
    ((isClosed_le p continuous_const).inter ((isClosed_le continuous_const p).inter
      (closed_seen F S U o d τ q n)))

end
end CoulombR12.PinRate
