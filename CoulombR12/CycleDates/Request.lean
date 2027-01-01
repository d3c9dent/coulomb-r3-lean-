import CoulombR12.CycleDates.Accept

/-! The two designated quantiles remain separated inside the actual sampling task. -/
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

def request (z : Entry obs cal ε η k a₀) : Pins.Request n :=
  Outer.issue F.base A (labels obs.hn (obs.hc z.x)) a₀.i (keys a₀) z.ext z.mid z.U z.V
    a₀.q.order.paths

def dates (z : Entry obs cal ε η k a₀) (d M : ℝ) (b : ℕ) :=
  Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H (request z)

def span (z : Entry obs cal ε η k a₀) :=
  Outer.delta F.base A (labels obs.hn (obs.hc z.x)) z.E z.ne

include z in
lemma omitted (h : Outer.delete cal A w.p (labels obs.hn (obs.hc z.x) z.ext)) :
    z.ext ∉ a₀.q.order.paths := by
  obtain ⟨i,m,f⟩ := Option.map_eq_some_iff.mp (z.cut_at h)
  have mid : a₀.q.order.π.middle = some (embedEdge a₀.J i) := by
    rw [a₀.middle,m]
    rfl
  rw [←f,Spread.onEdges_eq]
  exact z.co.res.gen.disjoint (a₀.q.order.π.mid mid)

include pay info caps full in
theorem admit (r : Rule F A a₀ obs.hn (obs.hc z.x) o) :
    Dates.Valid F.base A w (labels obs.hn (obs.hc z.x)) H b (request z) ∧
    ∀ p ∈ dates z d M b, (z.x,p) ∈ domain obs cal d M ε η k b a₀ o ∧
      span z/3 ≤ |p z.ext - p z.mid| := by
  let l₀ := labels obs.hn (obs.hc z.x)
  have short := (Scales.bounds w z.row z.col).2.2.1
  have cap := (pay.tests.floor z.row z.st.row z.col z.st.col).1
  have l := CycleStage.lane pay info z.x a₀.slot
  have off : ∀ j ∈ keys a₀, ¬Marks.marked F.base A.ψ (l₀ j) :=
    fun _ m => z.clear _ (member m)
  have sub : z.E ⊆ keys a₀ := fun _ m => (Set.Finite.mem_toFinset _).mpr (z.st.subset m)
  have part : ∀ j ∈ keys a₀, j ∈ H.edgeSet := fun _ m => inside m
  have wt : ∀ j ∈ z.E, (obs.paths z.x).N^(-Scales.lo w z.row z.col) ≤
      Graph.total F.base A (l₀ j) (obs.paths z.x).t₁ := by
    rw [l.data.size]
    exact fun _ m => z.st.floor _ (z.st.sub m)
  obtain ⟨v,q,g⟩ := z.plan.program l off sub part z.ok.2.2.1 wt caps short
    (cap.trans (by norm_num)) le_rfl (omitted z) (card.le.trans (z.small.trans full)) k Z obs.hn
  refine ⟨v,?_⟩
  intro p h
  have u := forget (hn:=obs.hn) (a₀:=a₀) (J₀:=request z) rfl rfl rfl v q h
  exact ⟨⟨z.ok,z.clear,r,u⟩,(g _ h).1⟩

end
end CoulombR12.CycleDates
