import CoulombR12.CycleDates.Request
import CoulombR3.Section3.SpreadGap

/-! The width and the weight stay tied to the same missing edge of the triggering loop. -/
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

open Spread (loose side spread localWeight localTime inner_loop inner_chords fundgap)

lemma gap {E : Finset (Sym2 (Fin n))} {W₁ : Sym2 (Fin n) → ℝ} {Δ T : ℝ}
    {e₀ f₀ : Sym2 (Fin n)} (cy : loopSet ⊤ E) (sub : (↑E : Set _) ⊆ (graphOf a₀).edgeSet)
    (ne : E.Nonempty) (test : T ≤ Δ * cycleMinWeight W₁ E ne)
    (wp : ∀ e ∈ E, 0 < W₁ e) (tp : 0 < T)
    (m : e₀ ∈ E) (l : f₀ ∈ E) (d : Δ / 3 ≤ p f₀ - p e₀) :
    ∃ y, loose a₀ y ∧ side a₀ y ∈ E ∧ Δ ≤ 3*w.g*spread a₀ p y ∧
      T ≤ 3*w.g*spread a₀ p y*W₁ (side a₀ y) := by
  obtain ⟨E,k,rfl⟩ := inner_loop cy sub
  obtain ⟨e,u,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨f,v,rfl⟩ := Finset.mem_image.mp l
  have m : E.Nonempty := ⟨_,u⟩
  let w₁ := localWeight a₀ W₁
  have b : ∀ j ∈ E, 0 < w₁ j := fun j h => wp _ (Finset.mem_image_of_mem _ h)
  rw [cycleMinWeight,Finset.inf'_image] at test
  obtain ⟨j,o,r,g⟩ := fundgap a₀.twigs k u v m (inner_chords k) (localTime a₀ p) d b tp test
  obtain ⟨h,t⟩ := Finset.mem_filter.mp o
  have he : j ∈ a₀.J.coe.edgeSet := by
    obtain ⟨_,p,_,rfl⟩ := k
    exact p.edges_subset_edgeSet (by simpa using h)
  induction j using Sym2.ind with
  | _ x y =>
    exact ⟨(x,y),⟨he,fun b => t ⟨he,b⟩⟩,Finset.mem_image_of_mem _ h,r,g⟩

def Found (z : Entry obs cal ε η k a₀) (p : Pins.Times n) :=
  ∃ y, loose a₀ y ∧ side a₀ y ∈ z.E ∧ span z ≤ 3*w.g*spread a₀ p y ∧
    (n:ℝ)^(-(2*Scales.lo w z.row z.col)) ≤ 3*w.g*spread a₀ p y*
      Graph.sums F.base A (labels obs.hn (obs.hc z.x)) (obs.paths z.x).t₁ (side a₀ y)

include z in
lemma found (h : span z / 3 ≤ |p z.ext - p z.mid|) : Found z p := by
  have hn := obs.hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have tp : 0 < (n:ℝ)^(-(2*Scales.lo w z.row z.col)) := by positivity
  have wp : ∀ e ∈ z.E, 0 < Graph.sums F.base A (labels obs.hn (obs.hc z.x))
      (obs.paths z.x).t₁ e := fun e m => z.st.seed.2.1 _ (z.st.sub m)
  rw [le_abs] at h
  rcases h with g|g
  · exact gap z.st.cy z.st.subset z.ne (z.st.span z.ne) wp tp z.plan.mid z.plan.ext g
  exact gap z.st.cy z.st.subset z.ne (z.st.span z.ne) wp tp z.plan.ext z.plan.mid
    (by rw [←neg_sub]; exact g)

include pay info caps full in
theorem sampling :
    ∃ o, Dates.Valid F.base A w (labels obs.hn (obs.hc z.x)) H b (request z) ∧
      ∀ p ∈ dates z d M b, (z.x,p) ∈ domain obs cal d M ε η k (b+1) a₀ o ∧ Found z p := by
  obtain ⟨o,r⟩ := choose z
  obtain ⟨u,q⟩ := admit caps pay info z full r
  refine ⟨o,u,fun p m => ⟨?_,found z (q p m).2⟩⟩
  obtain ⟨i,c,s,t,g⟩ := (q p m).1
  exact ⟨i,c,s,Admission.shift (F:=F) (hn:=obs.hn) t,g⟩

end
end CoulombR12.CycleDates
