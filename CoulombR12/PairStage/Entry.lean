import CoulombR12.PairStage.Marked

/-! A route for a tested pair rooted at its first endpoint, preserving its original predicate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairStage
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
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)
open ChordSection (Info zone)
open Admission (witnesses extract Eligible)
open Selection (decode)
open TreeVolume (project pack)
variable {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁} {h : Anchor.Mount a₀}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ δ μ₁)
    (z : Lone obs ε η δ μ₁ k a₀ x₁ h.slot.val)
    (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η μ₁ k (b+1) h)

structure Entry (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (ε η : ℝ) (k : ℕ) (a₀ : Specification.Route w H) where
  x : X
  e : LocalEdge (obs.paths x)
  I : Full n
  st : Stage F w A Λ β η k obs.hn (obs.hc x) e I (graphOf a₀)
  conn : I.Connected
  root : a₀.ξ.val.val = e.left
  act : Active a₀ (lim w.g k η)
  ok : ready obs ε η k a₀ x
  co : Compatible w F.base A β k obs.hn (obs.hc x) a₀

variable (sm : A.ψ/20 ≤ α₀)
    (z₀ : Entry obs ε η k a₀)
    {U V : Set (Test a₀)} {B₀ B₁ : ℝ≥0∞}

include caps ep fresh sm in
lemma Entry.funded (z : Entry obs ε η k a₀) :
    Funded obs ε η (debt w A) k a₀ z.x :=
  ⟨z.ok,z.act,z.co,z.st.budget (obs.first z.x) ep caps,
    z.st.paid (obs.first z.x) ep caps fresh sm⟩

def Entry.done (z : Entry obs ε η k a₀) (d M v : ℝ) (b : ℕ) (V : Set (Test a₀)) :=
  Captured obs d M v k b a₀ z.x V

lemma Entry.extend (h : z₀.done d M v b U) (s : U ⊆ V) : z₀.done d M v b V := by
  obtain ⟨u,p,g⟩ := h
  exact ⟨u,s p,g⟩

def Offers (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (d M ε θ v η C : ℝ) (k b : ℕ) (L : ℝ≥0∞) :=
  ∀ {H : Full n} (a₀ : Specification.Route w H), ∃ V : Set (Test a₀),
    Issued obs M ε Z v C θ η k b L V ∧ V.Nonempty ∧
      ∀ z : Entry obs ε η k a₀, z.done d M v b V

def Remains (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (d M ε θ v η C : ℝ) (k b : ℕ) (L : ℝ≥0∞) :=
  ∀ {H : Full n} (a₀ : Specification.Route w H), ∃ V : Set (Test a₀),
    Issued obs M ε Z v C θ η k b L V ∧ V.Nonempty ∧
      ∀ z : Entry obs ε η k a₀, Rest obs ε η (debt w A) k a₀ z.x → z.done d M v b V

include ep caps fresh pay info price box vp sm in
lemma offers (big : w.ζ < μ₁) (m₀ : MarkCost.Margin w A v θ τ (debt w A) μ₁)
    (rem : Remains obs d M ε θ v η C k b B₀) :
    Offers obs d M ε θ v η C k b (B₀ + amount w F.base A k η) := by
  intro H a₀
  obtain ⟨V,p,u,f⟩ := rem a₀
  obtain ⟨U,s,g⟩ := marked_graphs caps pay info price box vp m₀ big a₀
  refine ⟨V ∪ U,IntervalPool.join p s,u.mono subset_union_left,fun z => ?_⟩
  rcases g z.x (z.funded ep caps fresh sm) with h|h
  · exact z.extend (f z h) subset_union_left
  exact z.extend (U:=U) h subset_union_right

end
end CoulombR12.PairStage
