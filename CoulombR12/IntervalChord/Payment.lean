import CoulombR12.IntervalChord.Column

/-! The original installment is dominated at every required reading of every admitted schedule. -/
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

open TreeVolume (project pack Config)
open IntervalEvent (installment)
variable {G₀ : Volume.Shell a₀.q → Set (Inner (internal a₀))}
    (mg : ∀ L, MeasurableSet (G₀ L))
    (sub : ∀ L, extract a₀ '' allowed obs cal v T₁ p₀ V a₀ h.slot.val L ⊆ G₀ L)
    (incl : zone obs d M ε η μ₁ k (b+1) h ⊆ T₁)

def upper (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (p : LocalTestParams) (V : ℝ) (a₀ : Specification.Route w H) (j : Ed a₀.q)
    (G : Volume.Shell a₀.q → Set (Inner (internal a₀))) (L : Volume.Shell a₀.q) :=
  Interior.weight (internal a₀) (G L) (multiplier w cal A p V a₀ j L * power n (allowance w p))

include mg in
lemma measurable_upper (cal : Calibration F.base) (A : Graph.Settings) (p : LocalTestParams)
    (V : ℝ) (j : Ed a₀.q) (L : Volume.Shell a₀.q) :
    Measurable (upper w cal A p V a₀ j G₀ L) :=
  Interior.measurable_weight (mg L)

include fr slow in
lemma rest :
    MarkCost.rest F.base A a₀ h.slot.val obs.hn (obs.hc c₀.x) *
      ENNReal.ofReal (installment A p₀ c₀.s c₀.t c₀.f) ≤ power n (allowance w p₀) := by
  have z := IntervalDecision.save (obs.first c₀.x) c₀.hit slow.name_eq c₀.plain fr.terms.ep
    fr.terms.caps fr.log c₀.duo c₀.co (χ:=0) (.inl rfl)
  rwa [sub_zero] at z

include fr slow acc sub in
lemma pays {t : Pins.Times n} (e : (c₀.x,t) ∈ T₁)
    (sh : Volume.OnShell L a₀.F obs.hn (obs.hc c₀.x))
    (z : Phases (Ed a₀.q) × PhasePoint) (rel : Seeds.reads (Specification.Seat.zero a₀)
      (obs.paths c₀.x) (project a₀.q t) (boxScaleP0 n v) z) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) obs.hn (obs.hc c₀.x) *
      ENNReal.ofReal (installment A p₀ c₀.s c₀.t c₀.f) ≤
    upper w cal A p₀ V a₀ h.slot.val G₀ L
      (Seeds.extend (internal a₀) (read (internal a₀) (pack (project a₀.q t) z))) := by
  let q := pack (project a₀.q t) z
  have tr := obs.first c₀.x
  have reg := (fr.pay.survey.post c₀.x).1
  have cost : IntervalTail.Costs cal A p₀ (obs.paths c₀.x).N := by rw [tr.setup.size];exact fr.cost
  have hit : ((c₀.x.val,t),q) ∈ witnesses obs a₀ v T₁ L :=
    ⟨⟨(c₀.x,t),⟨e,sh⟩,rfl⟩,(Restriction.identify
      (acc c₀.x t e).real (obs.initial c₀.x)).mpr rel⟩
  have use : ((c₀.x.val,t),q) ∈ allowed obs cal v T₁ p₀ V a₀ h.slot.val L := by
    unfold allowed
    split
    · exact hit
    next unmarked =>
      have np := mt (IntervalPrice.pair_tag c₀.co h.slot.val) unmarked
      exact ⟨hit,IntervalQuick.located tr reg c₀.hit slow.name_eq rel (acc _ _ e).real
        fr.ready.bounds c₀.level np⟩
  have ok : read (internal a₀) q ∈ G₀ L := sub L ⟨_,use,rfl⟩
  rw [upper,Interior.weight,Seeds.read_extend,indicator_of_mem ok,multiplier]
  split
  next tag =>
    apply MarkCost.omit_one (B:=F.base) (L₁:=L) (A:=A) (Finset.mem_filter.mpr ⟨slow.mem,tag⟩)
      tr.setup.size sh (rest fr c₀ slow)
  exact IntervalQuick.pin_fee tr reg c₀.hit cost slow.name_eq slow.mem c₀.co c₀.level sh
    (rest fr c₀ slow)

end
end CoulombR12.IntervalChord
