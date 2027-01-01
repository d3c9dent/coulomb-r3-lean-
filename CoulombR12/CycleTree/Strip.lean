import CoulombR12.CycleInvoice.Ordinary

/-! Threshold connectivity after omitting an arbitrary prescribed chord, however large its weight. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTree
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

def eligible (a₀ : Specification.Route w H) (j : Sym2 (Fin n)) :=
  j ∈ (graphOf a₀).edgeSet ∧ Spread.removed a₀ ≠ some j

def rest (x : Point obs cal d M ε v η k b a₀) (j : Sym2 (Fin n)) :=
  if Spread.removed a₀ = some j then 0 else x.wt j

include x₁ in
lemma off (h : Spread.removed a₀ = some f₁) :
    f₁ ∉ Set.range (label a₀.q) := by
  obtain ⟨e,u,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,d,_⟩ := x₁.z.co.res.info
  rintro ⟨j,h⟩
  rw [Spread.onEdges_eq] at h
  have y : j.val = embedEdge a₀.J e := embed_inj H h
  exact (d e u).2 (y ▸ j.property)

include x₁ in
lemma available (h : f₁ ∈ keptSet a₀) : eligible a₀ f₁ := by
  obtain ⟨u,v⟩ := Finset.mem_inter.mp h
  exact ⟨(Set.Finite.mem_toFinset _).mp v, fun b => off x₁ b ((mem_retained _).mp u)⟩

lemma thresh :
    FirstEquality.High H.coe a₀.q.tree (rest x₁ ∘ embedEdge H) ((n:ℝ)^Scales.maximum w) := by
  have z : x₁.paths.N = n := (obs.first x₁.z.x).setup.size
  have np : 1 ≤ x₁.paths.N := by rw [z]; exact CycleGuide.n1 (obs:=obs)
  rw [←z]
  intro y l u v h b no
  have s := x₁.z.co.res
  have o : Spread.removed a₀ ≠ some (embedEdge H s(u,v)) := by
    intro r
    rw [Function.comp_apply,rest,ite_eq_left r] at b
    exact (lt_trans l b).not_ge (Real.rpow_nonneg (by linarith) _)
  rw [Function.comp_apply,rest,ite_eq_right o] at b
  have out : s(u,v) ∈ a₀.q.order.π.omitted := by
    by_contra j
    exact no (s.sub.1 (deleteEdges_adj.mpr ⟨h,j⟩))
  have mem : s(u,v) ∈ covered a₀.q.order.moves := by
    rw [Order.moves,covered_append]
    rcases Finset.mem_union.mp out with a|a
    · exact Finset.mem_union_left _ a
    rcases Finset.mem_union.mp a with a|a
    · have e : a₀.cut.map (embedEdge a₀.J) = some s(u,v) := by
        change Coordinates.Range.Given H a₀.mode = _
        rw [←s.choice];simpa using a
      obtain ⟨f,k,r⟩ := Option.map_eq_some_iff.mp e
      exact (o (by rw [Spread.removed,k,Option.map_some,Spread.onEdges_eq,r])).elim
    exact Finset.mem_union_right _ a
  have book := s.gen.record.full.book rfl s.gen.sound.blank.rooted
  obtain ⟨j,E,t,p,_⟩ := FirstEquality.group_of_high book mem (l.trans b)
    (fun _ _ => Binned.available np)
  apply Coordinates.around t.loop t.mem
  intro i j m ne
  have d : a₀.q.tree.Adj i j := edgeSet_mono s.sub.1 (p _ m ne)
  have g : Spread.removed a₀ ≠ some (embedEdge H s(i,j)) :=
    fun r => off x₁ r ⟨⟨_,d⟩,rfl⟩
  apply Adj.reachable
  refine ⟨d,?_⟩
  rw [Function.comp_apply,rest,ite_eq_right g]
  exact b.trans_le (t.least _ m ne)

lemma threshold :
    FirstEquality.High a₀.J.coe (part a₀.J a₀.q.tree) (rest x₁ ∘ imageEdge a₀)
      ((n:ℝ)^Scales.maximum w) :=
  (thresh x₁).part a₀.tree a₀.held.connect

end
end CoulombR12.CycleTree
