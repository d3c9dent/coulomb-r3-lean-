import CoulombR12.CycleDates.Known

/-! Certification of every reading of the enlarged Borel set, for both types of deletion. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleDates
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
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
open CycleStage (Entry)
open FirstEquality (Known Fixed mem_label fixed_edge)
open TreeVolume (project)
open Admission (Eligible)
open Reduction.Blocks (embedEdge)
open Spread (removed onEdges)
variable {p : Pins.Times n} {B : VlasovBackground} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {j₀ : Sym2 (Fin n)} {J₀ : Pins.Request n} {Y₀ : Set (X × Pins.Times n)}

variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ (PairStage.debt w A) μ₁)
    (growth : Seeds.Growth w D Z β η k n) (tests : Pruning.Tests w β k)
    (zp : 0 ≤ A.ζ)
variable (z : Entry obs cal ε η k a₀)
    (full : lim w.g k η ≤ b)
    (pr : Successive.Proper a₀.q.order)

variable {b₂ : ℕ} (limit : lim w.g k η ≤ b₂) (m₁ : MeasurableSet (domain obs cal d M ε η k b₂ a₀ o))

include pay info pr limit in
theorem eligible : Eligible obs cal d M ε k b₂ a₀ o m₁ := by
  rintro x t ⟨u,c,r,h,g⟩
  have co := compatible pr pay.eta u c r
  have smp := Admission.sample pay.opt.prep.term pay.opt.prep.delta
    (fun x => (pay.survey.post x).1) u
  let R := fill a₀ F.base A (labels obs.hn (obs.hc x)) t
  have l := CycleStage.lane pay info x a₀.slot
  have sz := u.2.1.2.1
  have valid : Dates.Valid F.base A w (labels obs.hn (obs.hc x)) H b₂ R :=
    fill_valid l.data.setup a₀.slot u.2.2.1 (sz.trans limit) c
  have safe := filled l (Outer.bound cal A M).1 g
  have hDate : t ∈ Dates.admitted F.base A w (labels obs.hn (obs.hc x)) H k b₂ d M Z R obs.hn :=
    insert_date h
  have re : Realizes F w cal A Λ β d M ε D Z k b₂ a₀.i a₀.q a₀.mode o
      (project a₀.q t) 0 a₀.F a₀.S (obs.paths x) :=
    ⟨obs.hn,obs.hc x,t,smp,co.res,co.seed,rfl,co.res.gen,co.dist,co.main,
     Response.readings rfl rfl valid safe hDate,fun _ _ => ⟨le_rfl,smp.data.date.le⟩,chosen r⟩
  refine ⟨co,smp,re,fun _ z => (Set.notMem_empty _ z).elim,Measured.restrict_band re
    (J:=R) rfl hDate (fun _ _ _ => rfl),?_,fun p => Stamped.exact_time a₀.span p _ hDate,?_⟩
  · intro j
    have y := mem_label a₀.span j
    by_cases z : Extraction.block F.base A w R.slot (labels obs.hn (obs.hc x) (label a₀.q j))
    · change -A.Tbar ≤ t (label a₀.q j)
      rw [Dates.anchor hDate y z]
      exact neg_nonpos.mpr A.tp.le
    exact le_trans (neg_le_neg (min_le_left ..)) (Dates.reading smp.data hDate y z).time.1
  intro j _ clear
  have a := mem_label a₀.span j
  exact ⟨R,Dates.reading smp.data hDate a (fun h => clear ((co.dist _ a).mp h.1))⟩

end
end CoulombR12.CycleDates
