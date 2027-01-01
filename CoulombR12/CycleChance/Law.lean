import CoulombR12.CycleChance.Fibre

/-! On the unmarked enlarged graph the boost is absent. Compare the normalized clock directly with the physical pin density. -/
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

def normal (z : Entry obs cal ε η k a₀) (j : Sym2 (Fin n)) (t : ℝ) :=
  let P := obs.paths z.x
  let l := labels obs.hn (obs.hc z.x)
  (ENNReal.ofReal (Graph.sums F.base A l P.t₁ j))⁻¹ *
    Volume.density F.base A.Tbar A.A (fun _ => P.t₁) (l j).left (l j).right (history P 0,t)

lemma normal_m (z : Entry obs cal ε η k a₀) (j : Sym2 (Fin n)) :
    Measurable (normal z j) := by
  have hn := obs.hn
  let P := obs.paths z.x
  let e := labels obs.hn (obs.hc z.x) j
  have h := Volume.density_meas (by exact_mod_cast (show 0 < n by omega)) F.base A.Tbar A.A
    (τ:=fun _ => P.t₁) measurable_const e.left e.right
  exact measurable_const.mul (h.comp (measurable_const.prodMk measurable_id))

variable (ep : 0 < η)

include caps ep in
lemma exact_mass (z : Entry obs cal ε η k a₀) (m : j₀ ∈ (graphOf a₀).edgeSet) :
    Graph.total F.base A (labels obs.hn (obs.hc z.x) j₀) (obs.paths z.x).t₁ =
      Graph.realMass F.base A (labels obs.hn (obs.hc z.x) j₀) (obs.paths z.x).t₁ := by
  have h := obs.first z.x
  have a := z.st.lower ep j₀ m
  rw [← h.setup.size] at a
  exact h.setup.toSetup.fixed (z.clear _ m) a caps

include pay caps ep in
lemma clock_le (x : Point obs cal d M ε v η k b a₀) (h : j₀ ∈ (graphOf a₀).edgeSet) :
    Specification.probability (clock x j₀) ≤ volume.withDensity (normal x.z j₀) := by
  let P := obs.paths x.z.x
  let e := labels obs.hn (obs.hc x.z.x) j₀
  have off := x.z.clear _ h
  have sch := (pay.survey.post x.z.x).1.toSchedule
  have a := exact_mass caps ep x.z h
  have b : Graph.ratio F.base A e P.t₁ = 1 := by
    rw [Graph.total,ite_eq_right off] at a
    exact div_eq_of_eq_mul (sch.setup.prefix_pos F.base A e ⟨sch.date.le,le_rfl⟩).ne'
      (by rw [one_mul];exact a)
  have l : clock x j₀ ≤ Dates.physical F.base A e := by
    have u := Volume.basic_time (w:=w) (i:=a₀.i) F.base A M off
    rw [show Graph.ratio F.base A e P.t₁ = 1 from b, ENNReal.ofReal_one,one_smul] at u
    exact u
  have p := (obs.first x.z.x).orbit.physical
  have r := Volume.time_measure p (sch.stop.trans F.base.hT_le_one) F.base A.Tbar A.A
    (τ:=fun _ => P.t₁) rfl e.left e.right
  have m : clock x j₀ univ = ENNReal.ofReal (Graph.total F.base A e P.t₁) :=
    Chords.clock_total sch e a₀.i
  have hn := obs.hn
  have mf : Measurable (fun t => Volume.density F.base A.Tbar A.A (fun _ => P.t₁)
      e.left e.right (history P 0,t)) :=
    (Volume.density_meas (by exact_mod_cast (show 0 < n by omega)) F.base A.Tbar A.A
      (τ:=fun _ => P.t₁) measurable_const e.left e.right).comp (measurable_const.prodMk measurable_id)
  change (clock x j₀ univ)⁻¹ • clock x j₀ ≤
    volume.withDensity ((ENNReal.ofReal (Graph.total F.base A e P.t₁))⁻¹ •
      (fun t => Volume.density F.base A.Tbar A.A (fun _ => P.t₁) e.left e.right (history P 0,t)))
  rw [withDensity_smul _ mf,r,m]
  exact Measure.le_iff.mpr fun T _ => mul_le_mul' le_rfl (l T)

end
end CoulombR12.CycleChance
