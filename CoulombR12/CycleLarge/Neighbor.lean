import CoulombR12.CycleLarge.Twin

/-! From the growth rule to physical bounds on all adjoining edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLarge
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
open Specification (Core twig)
open Spread (actualLayout record loose side spread)
open TreeVolume (pinLaw integrate infR spanR)
open CycleChance (Cover normal)
variable {pair : a₀.J.verts × a₀.J.verts} {G₀ R Q₁ L₀ Y ξ δ₁ p₀ q₀ : ℝ}
  {D₀ : Set PhasePoint} {l : ℕ}
  (ep : 0 < η) (z : Entry obs cal ε η k a₀)
open CycleSeat (chart ring view radius factor)
open TreeVolume (actual rate samplePin motion_true phaseDiff)
open Restoration (castPin)
open VelocityTest (code)
open Spread (wave)
variable (x₁ : Point obs cal d M ε v η k b a₀)
    {u₀ v₀ : a₀.J.verts} {p₁ q₁ Y₁ Y₂ : ℝ}
open CycleActual (snap date tree_date date_ok)
open CycleVisit (coast seeds)
open CycleShift (sep Aligned NearPath Tame Follows)
open TreeVolume (lost truth datum)
open VelocityTest (place rootAt)
open Spread (stem)
variable {j₁ : Core a₀.q a₀.J}
open TreeVolume (Down)
open Specification (twig_parent)
open CycleAlign (start dev Room)
open VelocityPath (Controlled Smooth errorFee)
open VelocityTest (radExp)
open Specification (insideCost)
open CycleShift (amp)
open Marks (raw)
open CycleActual (Shot pos vel)
variable {U : ℝ}
open CycleActual (Slot normAt fee)
open CycleGuide (Data Light Safe tol mult Localized tol_pos)
open Spread (Bin bin tall)
open CycleSeat (watch ticket)
open CycleChance (chance)
variable {i₀ : ℕ}
open CycleBins (Rate Good Change Takes)
open CycleActual (leg)
open Spread (exceeds ringOf self_mem ring_mk)
variable (ch : loose a₀ pair) {Y₀' : Set ℝ}
open Spread (Mild Layout)
open CycleBins (Grid Funds degree radiusMax)
open Returns (Buffered Subpower)
open Comparison (region)
open TreeVolume (markFee markFee_pos boundsR)
open CycleSeat (factor radius)
variable {α : ℝ}
open CycleBins (Jfac allowance openFee heldFee)
open CycleRetiming (positive)
open CycleFunds (Accepted)
open TreeVolume (OnPath)
variable {B₀ : ℝ} {p₃ : Pins.Times n} {i₅ r₁ h₁ e₁ : ℝ}
open CycleInvoice (Price alpha beta tax)
open VelocityTest (keptSet imageEdge upEdge downEdge)
open Reduction Coordinates.Replay
open Reduction.Blocks (embed_inj)
open FirstEquality (part mem_retained)
variable {f₁ f₂ i₆ j₂ : Sym2 (Fin n)} {M₁ M₂ B₁ : ℝ}
variable (rk : graphNullity (graphOf a₀).coe ≤ 1)
open Spread (onEdges_eq inner_loop retained_of_ne)
open Coordinates.Range (Given)
open CycleTree (At eq_at le_at at_le top runner debt available eligible expo big)
open VelocityTest (Two)
open CycleActual (leg)
open Passages.Individual (Isolated)

open VelocityTest (name)

lemma named (m : f₁ ∈ (graphOf a₀).edgeSet) : name (leg x₁ f₁) = f₁ :=
  labels_spec _ _ _ (SimpleGraph.not_isDiag_of_mem_edgeSet _ ((graphOf a₀).edgeSet_subset m))

include caps ep in
lemma mass (m : f₁ ∈ (graphOf a₀).edgeSet) :
    x₁.wt f₁ = Dates.mass F.base A (leg x₁ f₁) :=
  (CycleChance.exact_mass caps ep x₁.z m).trans
    ((obs.first x₁.z.x).setup.toSetup.real_end ..)

include pay caps ep in
lemma weak (m : f₁ ∈ (graphOf a₀).edgeSet) (h : ¬ Isolated F.base (leg x₁ f₁) A.ε) :
    x₁.wt f₁ < (n:ℝ)^(2*w.p.lam) := by
  have g := (pay.survey.post x₁.z.x).1
  rw [mass caps ep x₁ m,←g.size]
  exact lt_of_not_ge (fun p => h (g.actual.large _ p))

lemma close {l : Fin n} (m : i ∈ (graphOf a₀).verts) (d : i ≠ l)
    (s : (n:ℝ)^η < x₁.wt s(i,l)) : s(i,l) ∈ (graphOf a₀).edgeSet := by
  by_contra u
  have p : (⊤ : SimpleGraph (Fin n)).Adj i l := d
  exact x₁.z.st.gr.done.2.1 _ (.inl ⟨i,m,l,p,u,s,rfl⟩)

lemma incident {e₁ e₂ : LocalEdge (obs.paths x₁.z.x)}
    (m₁ : name e₁ ∈ (graphOf a₀).edgeSet)
    (adj : e₁.Adj e₂) (le : η < δ)
    (p : (obs.paths x₁.z.x).N^δ ≤ Marks.weight e₂ σ A.Tbar A.A) :
    name e₂ ∈ (graphOf a₀).edgeSet ∧ (n:ℝ)^δ ≤ x₁.wt (name e₂) := by
  have t := obs.first x₁.z.x
  rw [t.setup.size,←Binned.own F A obs.hn (obs.hc x₁.z.x) e₂] at p
  have h := p.trans (Incidence.physical t _)
  have g : (n:ℝ)^η < x₁.wt (name e₂) :=
    (Real.rpow_lt_rpow_of_exponent_lt (big obs.hn) le).trans_le h
  have m : (graphOf a₀).Adj e₁.left e₁.right := m₁
  have l := (graphOf a₀).edge_vert m
  have r := (graphOf a₀).edge_vert m.symm
  refine ⟨?_,h⟩
  have q : e₂.left ∈ (graphOf a₀).verts ∨ e₂.right ∈ (graphOf a₀).verts := by
    rcases adj.2 with x|x|x|x
    · exact Or.inl (x ▸ l)
    · exact Or.inr (x ▸ l)
    · exact Or.inl (x ▸ r)
    · exact Or.inr (x ▸ r)
  rcases q with a|b
  · exact close x₁ a e₂.property.2.2 g
  unfold name at g ⊢
  rw [Sym2.eq_swap] at g ⊢
  exact close x₁ b e₂.property.2.2.symm g

lemma neighbors (m : f₁ ∈ (graphOf a₀).edgeSet) (p : η < δ)
    (u : ∀ j ∈ (graphOf a₀).edgeSet, j ≠ f₁ → x₁.wt j < (n:ℝ)^δ) :
    Marks.low (leg x₁ f₁) σ A.Tbar A.A δ := by
  intro f a
  have neq := (VelocityTest.name_ne obs.hn (obs.hc x₁.z.x) a).symm
  have g := named x₁ m
  rw [g] at neq
  by_contra! b
  obtain ⟨v,t⟩ := incident x₁ (g.symm ▸ m) a p b.le
  exact (u _ v neq).not_ge t

end
end CoulombR12.CycleLarge
