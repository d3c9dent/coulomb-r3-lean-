import CoulombR12.IntervalChord.Small

/-! R12 proposition on the interval test including the sparse cyclic case. No chord estimate is assumed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalChord
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}

    {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁}
    {r M₀ : ℕ} {θ V : ℝ} {p₀ : LocalTestParams}
open Reduction (lim)
open IntervalMarks (allowance)
open IntervalRemaining (Slow)
open IntervalPermit (Entry)
open IntervalPool (limit)
open IntervalPrice (region charge)
open Admission (witnesses extract origin Sources Eligible)
open ChordSection (Info restricted zone)
open CoulombR12.Tree (μ₁)
open Monitor (α₀)
open Seeds (Test)
open Allocation (Issued)
open Selection (decode)
open VelocityTest (name)
variable (fr : IntervalCost.Frame F S w cal A Λ β d M ε D Z c d₁ D₁ v C θ η τ k b m r M₀ J₁ obs p₀)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (cash : ChordSection.fee F w cal A n ≤ power n (p₀.nu/4))
    (c₀ : Entry obs ε η k a₀ p₀ V)
    (slow : Slow c₀ μ₁ α₀ h.slot.val)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η μ₁ k (b+1) h)

variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    (par : Integrals.Parameters F S w A c d₁ D₁ m M₀ G₂)
    (inp : Seeds.Inputs F w cal A Λ d ε D Z β v η k b)
    (hw : Returns.returnCondition W F.toDensity)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (ranked : Ranks.Enough r) (cheap : Seeds.affordable w v) (slack : ε < 9*θ)
    {l₅ : ℕ} (hl : l₅ ≤ w.g+1) (ls : IntervalEvent.Listed w Λ)
    (dp : 0 < D)
    (terms : IntervalCost.Terms w A p₀ θ v η τ d)

include par inp hw safe ranked cheap slack hl ls dp in
theorem proposition_interval
    (t : IntervalCost.Terms w A (Scales.params w l₅) θ v η τ d) :
    Monitor.Charge F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m) β
      (Budget.launch F S G₂ J₅) (fun obs => IntervalBook.Event obs (Scales.params w l₅)) := by
  refine IntervalCost.interval_of_chord par inp hw safe ranked cheap slack hl ls t ?_
  obtain ⟨base,sv,ds⟩ := small t
  obtain ⟨ge,et⟩ := tiny inp t
  have sv₀ : 3*v ≤ 1/10000 := by linarith only [sv,scale.1,scale.2]
  have mg : μ₁ ≤ 1/10 := by linarith only [scale.2]
  obtain ⟨_,_,accuracy⟩ := Primitive.accurate Primitive.full F w A
  let p := Scales.params w l₅
  let N := lim w.g k η
  have std := inp.std
  filter_upwards with M
  filter_upwards with C
  refine ⟨budget w F.base A k η,finite w F.base A k η,?_⟩
  filter_upwards [accuracy,
    Comparison.checks F S par.cp.cp par.dn.le par.dl (le_refl 0),
    Comparison.controls F w A std.supply,Binned.bounded F w A std.delta,
    Repeated.outbound F w A std.delta,
    SingleAnchor.limits F w cal A Λ d M ε Z dp ge std.delta base t.vp.le sv,
    ChordData.scales F sv₀,ChordData.reaches F A (bulkKStar w.β),
    AnchorPath.room w cal mg,FineGate.sizes F w Z k (b+1) N scale.2,
    Triangle.affordable F w cal A D₁,DoubleLaunch.affordable F w cal A,
    AnchorMeasure.boxes F w Z k (b+1) scale.1,
    ChordSection.mild F w cal A (p.nu/4) (by linarith [p.hnu_pos])]
    with n ac chk ct bd out lm sc reach room sz one two box cash X obs _ fr
  have term : Graph.Terminal w D Z n := fr.pay.opt.prep.term
  intro H a₀ V
  refine remaining fr ?_ box cash a₀ V
  refine ⟨std.len,et,ds,fun x i => ⟨fr.pay.survey.init x i,fr.pay.survey.core x i⟩,?_,
    chk,par.rep,fr.ready,lm term,sc,reach,room,std.supply,sz,one,two⟩
  intro x
  have s := (obs.good x).start
  have h := obs.first x
  refine ⟨s,?_,(ac h s std.delta term).1,ct h s std.delta term,bd h s term,out h s term⟩
  rw [obs.initial]
  exact fr.pay.survey.core x

end
end CoulombR12.IntervalChord
