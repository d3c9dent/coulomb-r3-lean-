import CoulombR12.CycleDates.Rule

/-! Joint measurability of the extended admissible set, including the signed cut and flexible dates. -/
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

def domain (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε η : ℝ) (k b : ℕ) (a₀ : Specification.Route w H)
    (o : Bool) :=
  {z : X × Pins.Times n |
    ready obs ε η k a₀ z.1 ∧ Clear F A a₀ obs.hn (obs.hc z.1) ∧
    Rule F A a₀ obs.hn (obs.hc z.1) o ∧
    z.2 ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.1) H (blank a₀) ∧
    Good a₀ F.base A (labels obs.hn (obs.hc z.1)) k (Outer.constant cal A M) z.2}

lemma known_rule (len : a = A.Tbar) (o : Bool) :
    Known fun x => Rule F A a₀ obs.hn (obs.hc x) o := by
  have s := Draws.book obs len
  refine Known.each fun i _ => ?_
  by_cases h : i ∈ cyclic a₀.J.coe
  · have m := inside (a₀:=a₀) (j₀:=onEdges a₀.J i) ((Set.Finite.mem_toFinset _).mpr (ring h))
    have f := fixed_edge obs.hn obs.hc m
    simp only [edge_eq]
    refine (Known.const _).both ?_
    cases o with
    | false => exact Known.le (s.dStar f) (s.read.number.pow_const _)
    | true => exact (s.isolated f A.ε).both (Known.le (s.height f) (s.read.number.pow_const _))
  simp only [h,false_and]
  exact Known.const _

lemma known (len : a = A.Tbar) (o : Bool) :
    MeasurableSet (domain obs cal d M ε η k b a₀ o) := by
  have s := Draws.book obs len
  have u := s.along (Prod.fst (β:=Pins.Times n)) measurable_fst
  have mt := u.admitted obs.hn (fun z => obs.hc z.1) w H measurable_snd k b d M Z (blank a₀)
    (fun _ _ _ => MeasurableSet.univ)
  have cl : Known fun x => Clear F A a₀ obs.hn (obs.hc x) := by
    refine Known.each fun i y => ?_
    have m := inside (a₀:=a₀) (j₀:=i) ((Set.Finite.mem_toFinset _).mpr y)
    exact (s.mark (fixed_edge obs.hn obs.hc m) A.ψ).neg
  refine ((Admission.ready_known (obs:=obs) len a₀ ε η k).comp measurable_fst).both
    ((cl.comp measurable_fst).both
      (((known_rule (a₀:=a₀) (obs:=obs) len o).comp measurable_fst).both (mt.both ?_)))
  refine Known.each fun j m => ?_
  have f := fixed_edge obs.hn (fun z : X × Pins.Times n => obs.hc z.1) (inside m)
  have h : Measurable fun z : X × Pins.Times n => z.2 j :=
    (measurable_pi_apply j).comp measurable_snd
  exact ((Known.const _).both ((Known.const _).both (u.weak f w.p))).imp
    (Known.le (h.sub (u.quantile f (1/2))).abs
      ((measurable_const.mul (u.read.number.log.pow_const 2)).mul
        ((u.quantile f (3/4)).sub (u.quantile f (1/4)))))

end
end CoulombR12.CycleDates
