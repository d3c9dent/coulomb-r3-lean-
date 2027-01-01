import CoulombR12.CycleChance.Fibre

/-! Unions on the probability fibres are charged before dropping any of the omitted times. -/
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

lemma union_chance (x : Point obs cal d M ε v η k b a₀) :
    chance (fun z => u₁ z ∨ u₂ z) x ≤ chance u₁ x + chance u₂ x := by
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  rintro _ ⟨y,h,s,r,p,a|a⟩
  · exact Or.inl ⟨y,h,s,r,p,a⟩
  exact Or.inr ⟨y,h,s,r,p,a⟩

lemma sum_chance (f : ι → Point obs cal d M ε v η k b a₀ → Prop)
    (take : ∀ x, u x → ∃ i, f i x) (x : Point obs cal d M ε v η k b a₀) :
    chance u x ≤ ∑ i, chance (f i) x := by
  let E := fun i => {r | stitch a₀.q (project a₀.q x.p,r) ∈ fibre (f i) x}
  refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le _ E)
  rintro _ ⟨y,h,s,r,p,a⟩
  obtain ⟨i,l⟩ := take _ a
  exact mem_iUnion.mpr ⟨i,y,h,s,r,p,l⟩

namespace Cover

lemma union (h : Cover θ K₁ u₁) (r : Cover θ K₂ u₂) :
    Cover θ (K₁+K₂) (fun x => u₁ x ∨ u₂ x) := by
  intro L
  obtain ⟨g,m,p,t⟩ := h L
  obtain ⟨g',m',p',t'⟩ := r L
  refine ⟨fun x => g x + g' x,m.add m',?_,?_⟩
  · rw [lintegral_add_left m,add_mul]
    exact add_le_add p p'
  intro x e
  refine (mul_le_mul' le_rfl (union_chance x)).trans ?_
  rw [mul_add]
  exact add_le_add (t x e) (t' x e)

lemma family (f : ι → Point obs cal d M ε v η k b a₀ → Prop)
    (each : ∀ i, ∀ x, f i x → Cover θ K₁ (f i))
    (sz : ∀ x, u x → (Fintype.card ι:ℝ≥0∞)*K₁ ≤ K)
    (take : ∀ x, u x → ∃ i, f i x) : Cover θ K u := by
  by_cases some : ∃ x, u x
  swap
  · exact empty (fun x h => some ⟨x,h⟩)
  obtain ⟨x,h⟩ := some
  have all (i) : Cover θ K₁ (f i) := by
    by_cases has : ∃ z, f i z
    · exact each i _ has.choose_spec
    exact empty (fun z p => has ⟨z,p⟩)
  intro L
  choose g m p r using fun i => all i L
  refine ⟨fun z => ∑ i, g i z,Finset.measurable_sum _ (fun _ _ => m _),?_,?_⟩
  · rw [lintegral_finsetSum _ (fun _ _ => m _)]
    refine (Finset.sum_le_sum fun i _ => p i).trans ?_
    rw [←Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_left (sz x h) _
  intro z e
  refine (mul_le_mul' le_rfl (sum_chance f take z)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => r i z e

end Cover

end
end CoulombR12.CycleChance
