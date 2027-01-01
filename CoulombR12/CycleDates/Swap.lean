import CoulombR12.CycleDates.Fill

/-! Changing the requested intervals preserves the exact readings and the variation constraint. -/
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

lemma change_request {R R' : Pins.Request n}
    (slot : R.slot = R'.slot) (where₀ : R.prescribed = R'.prescribed)
    (sync : R.sync = R'.sync)
    (use₀ : ∀ j ∈ R'.prescribed, p j ∈ R'.target j)
    (t₀ : p ∈ Dates.admitted B A w l₀ H k b d M Z R hn) :
    p ∈ Dates.admitted B A w l₀ H k b d M Z R' hn := by
  refine ⟨?_,t₀.2⟩
  intro j h
  have u := t₀.1 j h
  by_cases m : j ∈ R'.prescribed
  · simp only [Dates.choices,Dates.allowed,Dates.window,Dates.governed,slot,sync,where₀,
      ite_eq_left m] at u ⊢
    split at u
    next yes => simpa only [ite_eq_left yes] using u
    next no =>
      rw [ite_eq_right no]
      exact ⟨⟨use₀ j m,u.1.2⟩,u.2⟩
  have same : Dates.governed B A w.p l₀ H k R j ↔ Dates.governed B A w.p l₀ H k R' j :=
    by simp only [Dates.governed,sync]
  by_cases v : Dates.governed B A w.p l₀ H k R' j
  · simpa only [Dates.choices,Dates.allowed,Dates.window,slot,where₀,ite_eq_right m,
      ite_eq_left (same.mpr v),ite_eq_left v] using u
  simpa only [Dates.choices,Dates.allowed,Dates.window,slot,where₀,ite_eq_right m,
    ite_eq_right (mt same.mp v),ite_eq_right v] using u

lemma insert_date (t₀ : p ∈ Dates.admitted B A w l₀ H k b d M Z (blank a₀) hn) :
    p ∈ Dates.admitted B A w l₀ H k b d M Z (fill a₀ B A l₀ p) hn :=
  change_request (R:=blank a₀) rfl rfl rfl (fun _ _ => mem_insert _ _) t₀

lemma forget {K : ℝ}
    (slot : J₀.slot = a₀.i) (where₀ : J₀.prescribed = keys a₀)
    (sync : J₀.sync = a₀.q.order.paths)
    (valid : Dates.Valid B A w l₀ H b J₀)
    (safe : Moments.Compatible B A w K l₀ H k J₀)
    (t₀ : p ∈ Dates.admitted B A w l₀ H k b d M Z J₀ hn) :
    p ∈ Dates.admitted B A w l₀ H k b d M Z (blank a₀) hn ∧ Good a₀ B A l₀ k K p := by
  refine ⟨change_request slot where₀ sync (fun _ _ => trivial) t₀,?_⟩
  intro j m g
  have h : j ∈ J₀.prescribed := where₀.symm ▸ m
  have y := inside m
  exact safe j y h ⟨sync.symm ▸ g.1,g.2⟩ _ (Dates.target_time valid t₀ y h)

end
end CoulombR12.CycleDates
