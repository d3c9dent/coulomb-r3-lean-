import CoulombR12.CycleBill.Add

/-! An integrated majorant purchases a legal test on each side of the prescribed cut. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBill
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

variable {u u₁ u₂ : Point obs cal d M ε v η k b a₀ → Prop}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (caps : 4*w.α < min A.κ (10*A.a))
    (full : lim w.g k η ≤ b)
    (pr : Successive.Proper a₀.q.order)

abbrev All (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε θ v η : ℝ) (k b : ℕ)
    (a₀ : Specification.Route w H) (K : ℝ≥0∞) :=
  Bound θ K (fun _ : Point obs cal d M ε v η k b a₀ => True)

include pay info pr full in
theorem issue (a : All obs cal d M ε θ v η k b a₀ K) (o : Bool) :
    ∃ u : Test a₀, Issued obs M ε Z v C θ η k b K {u} ∧
      ∀ z : Entry obs cal ε η k a₀, Dates.Valid F.base A w (labels obs.hn (obs.hc z.x))
        H b (CycleDates.request z) →
      (∀ p ∈ dates z d M b, (z.x,p) ∈ domain obs cal d M ε η k (b+1) a₀ o ∧ Found z p) →
      u.Captures obs d M v k b z.x 1 := by
  choose g m cost pass using a
  have dm := CycleDates.known (a₀:=a₀) (obs:=obs) (cal:=cal) (ε:=ε) (d:=d) (M:=M)
    (η:=η) (k:=k) (b:=b+1) info.len o
  have ok := CycleDates.eligible pay info pr (full.trans (Nat.le_succ _)) dm
  let G := fun L => g L ∘ read (internal a₀)
  have mg : ∀ L, Measurable (G L) := fun L => (m L).comp (Seeds.read_meas _)
  let u := Admission.trial obs a₀ o dm (U:=G) mg
  refine ⟨u,Allocation.issue pay (Admission.valid ok mg) ?_,?_⟩
  · intro p e
    let L := decode p a₀.q a₀.F e
    change localCost (laws w cal A v L a₀.F) (internal a₀) (G L) ≤ K * Seeds.target θ v a₀
    exact (expense (m L) _).le.trans (cost L)
  intro z valid here
  refine ⟨CycleDates.request z,rfl,valid,?_⟩
  refine Seeds.ordinary (b:=b+1) (k:=k) (Λ:=Λ) (ε:=ε) (D:=D) (Z:=Z) (β:=β)
    (pay.survey.post z.x).1.toSchedule (fun t e => ⟨(z.x,t),(here _ e).1,rfl⟩)
    (fun t e => (ok z.x t (here t e).1).real) ?_
  intro t ht L s y r
  let x : Point obs cal d M ε v η k b a₀ := ⟨z,t,ht,(here t ht).2,L,s,y,r⟩
  change x.cost * 1 ≤ g L (read _ (Seeds.extend _ x.record))
  rw [mul_one,Seeds.read_extend]
  exact pass L x rfl trivial

include pay info caps full in
theorem offers (h : ∀ {H : Full n} (a₀ : Specification.Route w H),
    ∀ _ : Entry obs cal ε η k a₀, All obs cal d M ε θ v η k b a₀ K) :
    CycleStage.Offers obs cal d M ε θ v η C k b (K+K) := by
  intro H a₀
  by_cases has : Nonempty (Entry obs cal ε η k a₀)
  swap
  · obtain ⟨u,h⟩ := IntervalPool.idle pay a₀ θ
    exact ⟨{u},h.more bot_le,singleton_nonempty _,fun z => (has ⟨z⟩).elim⟩
  obtain ⟨z⟩ := has
  obtain ⟨u,g,q⟩ := issue pay info full z.co.proper (h _ z) false
  obtain ⟨v,g',q'⟩ := issue pay info full z.co.proper (h _ z) true
  refine ⟨{u} ∪ {v},IntervalPool.join g g',⟨u,Or.inl rfl⟩,?_⟩
  intro y
  obtain ⟨o,p,t⟩ := CycleDates.sampling caps pay info y full
  cases o
  · exact ⟨u,Or.inl rfl,q y p t⟩
  exact ⟨v,Or.inr rfl,q' y p t⟩

end
end CoulombR12.CycleBill
