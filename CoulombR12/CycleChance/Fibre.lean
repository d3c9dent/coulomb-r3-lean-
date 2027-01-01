import CoulombR12.CycleBill.Issue

/-! Pointwise disintegration on discarded times. A fibre need not be measurable. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleChance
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
open CycleDates (Found dates domain keys)
open Interior (innerLaw)
open RootMove (Space recorded)
open TreeVolume (pack Config)
open Restriction (localCost)
open Specification (Seat)
open Selection (decode)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
  {K K₁ K₂ κ : ℝ≥0∞} {ι : Type} [Fintype ι]
open CycleBill (Point Bound)
open Specification (omittedIntegral stitch probabilities project_stitch)
open FirstEquality (Rest)
variable {u u₁ u₂ : Point obs cal d M ε v η k b a₀ → Prop}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (caps : 4*w.α < min A.κ (10*A.a))
    (full : lim w.g k η ≤ b)
    (pr : Successive.Proper a₀.q.order)

def fibre (u : Point obs cal d M ε v η k b a₀ → Prop)
    (x : Point obs cal d M ε v η k b a₀) : Set (Pins.Times n) :=
  {t | ∃ y : Point obs cal d M ε v η k b a₀, y.z = x.z ∧ y.shell = x.shell ∧
    y.record = x.record ∧ y.p = t ∧ u y}

abbrev clock (x : Point obs cal d M ε v η k b a₀) :=
  Seeds.clocks w F.base A M a₀ obs.hn (obs.hc x.z.x)

def chance (u : Point obs cal d M ε v η k b a₀ → Prop)
    (x : Point obs cal d M ε v η k b a₀) :=
  omittedIntegral a₀.q (clock x) (fibre u x) (project a₀.q x.p)

def Cover (θ : ℝ) (K : ℝ≥0∞) (u : Point obs cal d M ε v η k b a₀ → Prop) :=
  ∀ L : Volume.Shell a₀.q, ∃ g : Space a₀ → ℝ≥0∞, Measurable g ∧
    (∫⁻ s, g s ∂innerLaw (laws w cal A v L a₀.F) (internal a₀)) ≤ K * Seeds.target θ v a₀ ∧
    ∀ x : Point obs cal d M ε v η k b a₀, x.shell = L → x.cost * chance u x ≤ g x.record

lemma same {x y : Point obs cal d M ε v η k b a₀} (e : y.z = x.z) :
    y.cost = x.cost := congrArg (fun z : Entry obs cal ε η k a₀ =>
      CyclePair.charge F A a₀ obs.hn (obs.hc z.x)) e

include pay in
lemma chance_le (x : Point obs cal d M ε v η k b a₀) : chance u x ≤ 1 :=
  Seeds.drop_omitted (B:=F.base) (hn:=obs.hn) (hc:=obs.hc x.z.x) (a₀:=a₀)
    (pay.survey.post x.z.x).1.toSchedule

include pay in
lemma lift (a : Bound θ K u) : Cover θ K u := by
  intro L
  obtain ⟨g,m,f,h⟩ := a L
  refine ⟨g,m,f,?_⟩
  intro x e
  by_cases b : chance u x = 0
  · rw [b,mul_zero]; exact bot_le
  obtain ⟨_,y,ey,es,er,_,v⟩ := nonempty_of_measure_ne_zero b
  refine (mul_le_of_le_one_right' (chance_le pay x)).trans ?_
  rw [←same ey,←er]
  exact h y (es.trans e) v

lemma mono (h : ∀ x, u x → u₁ x) (x : Point obs cal d M ε v η k b a₀) :
    chance u x ≤ chance u₁ x := by
  apply measure_mono
  rintro _ ⟨y,z,s,r,p,l⟩
  exact ⟨y,z,s,r,p,h _ l⟩

namespace Cover

lemma imp (h : Cover θ K₁ u₁) (f : ∀ x, u x → u₁ x) (k : K₁ ≤ K) : Cover θ K u := by
  intro L
  obtain ⟨g,m,p,t⟩ := h L
  exact ⟨g,m,p.trans (mul_le_mul' k le_rfl),fun x e =>
    (mul_le_mul' le_rfl (mono f x)).trans (t x e)⟩

lemma empty (h : ∀ x, ¬u x) : Cover θ K u := by
  intro L
  refine ⟨fun _ => 0,measurable_const,by simp,?_⟩
  intro x _
  have e : fibre u x = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (by rintro _ ⟨y,_,_,_,_,a⟩; exact h y a)
  simp [chance,e,omittedIntegral]

end Cover

end
end CoulombR12.CycleChance
