import CoulombR12.CycleTree.Bill

/-! In rank one there are no restored internal edges, and absent a prescribed cut the missing edge has minimum weight. -/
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

variable (rk : graphNullity (graphOf a₀).coe ≤ 1)
open Spread (onEdges_eq inner_loop retained_of_ne)
open Coordinates.Range (Given)

include rk in
lemma no_bridges : insideCost a₀.q a₀.J = 0 :=
  a₀.rank_one ((Spread.rank_map a₀.J a₀.conn).le.trans rk)

include rk in
lemma other (p : f₁ ∈ x₁.z.E) (miss : f₁ ∉ Set.range (label a₀.q)) (f : Sym2 (Fin n)) :
    ∃ g ∈ keptSet a₀, g ∈ x₁.z.E ∧ g ≠ f := by
  have d : ({f₁,f} : Finset _).card < x₁.z.E.card :=
    lt_of_le_of_lt (Finset.card_insert_le _ _) (by
      rw [Finset.card_singleton]
      exact loop_card x₁.z.st.cy)
  obtain ⟨g,mem,z⟩ := Finset.exists_mem_notMem_of_card_lt_card d
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at z
  exact ⟨_,retained_of_ne rk (x₁.z.st.subset p) miss (x₁.z.st.subset mem) z.1,mem,z.2⟩

include rk in
lemma missing (u : a₀.cut = none) :
    ∃ e ∈ x₁.z.E, e ∉ Set.range (label a₀.q) ∧ ∀ f ∈ x₁.z.E, x₁.wt e ≤ x₁.wt f := by
  have rank : graphNullity a₀.J.coe = 1 := by
    rw [Spread.rank_map _ a₀.conn]
    exact le_antisymm rk (x₁.z.st.full.trans x₁.z.st.grows)
  obtain ⟨E,cy,k⟩ := inner_loop x₁.z.st.cy x₁.z.st.subset
  obtain ⟨X,Y,_,_,core,_,_,_,_,_,low⟩ := x₁.z.co.res.info
  obtain ⟨x,rfl,p,v⟩ := low u rank
  rw [unique_loop rank cy] at p v
  rw [←k]
  refine ⟨onEdges a₀.J x,Finset.mem_image_of_mem _ p,?_,?_⟩
  · rintro ⟨j,h⟩
    rw [onEdges_eq] at h
    have eq : j.val = embedEdge a₀.J x := embed_inj H h
    have d : j.val ∈ a₀.q.order.π.core := by
      rw [eq,core]
      exact List.mem_toFinset.mpr (by exact List.mem_cons_self)
    have lost : TreeVolume.lost a₀.q j := by
      rw [TreeVolume.lost,Order.forest,Coordinates.Plan.tree,edgeSet_deleteEdges]
      exact fun z => z.2 (Finset.mem_union_right _ d)
    have inside : j.val ∈ a₀.J.edgeSet := by
      rw [eq,← a₀.J.image_coe_edgeSet_coe]
      exact ⟨x,(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp
        (cyclic_iff.mpr ⟨E,cy,p⟩)).1,rfl⟩
    have pos : 0 < insideCost a₀.q a₀.J := Finset.card_pos.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,lost,inside⟩⟩
    exact (a₀.rank_one rank.le).not_gt pos
  · intro f m
    obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp m
    rw [onEdges_eq,onEdges_eq]
    exact v y q

end
end CoulombR12.CycleTree
