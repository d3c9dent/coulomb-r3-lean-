import CoulombR12.CycleBill.Point

/-! Combine pointwise bounds before integrating the omitted dates. No choice of a chord has to be uniform in those dates. -/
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

namespace Bound

lemma imp (h : Bound θ K u₁) (sub : ∀ x, u x → u₁ x) : Bound θ K u := by
  intro L
  obtain ⟨g,m,p,r⟩ := h L
  exact ⟨g,m,p,fun x e q => r x e (sub _ q)⟩

lemma more (h : Bound θ K₁ u) (inc : K₁ ≤ K) : Bound θ K u := by
  intro L
  obtain ⟨g,m,p,r⟩ := h L
  exact ⟨g,m,p.trans (mul_le_mul_left inc _),r⟩

lemma empty (e : ∀ x, ¬u x) : Bound θ K u :=
  fun _ => ⟨fun _ => 0,measurable_const,by simp,fun x _ p => (e x p).elim⟩

lemma union (h : Bound θ K₁ u₁) (r : Bound θ K₂ u₂) :
    Bound θ (K₁+K₂) (fun x => u₁ x ∨ u₂ x) := by
  intro L
  obtain ⟨g,m,p,t⟩ := h L
  obtain ⟨g',m',p',t'⟩ := r L
  refine ⟨fun x => g x + g' x,m.add m',?_,?_⟩
  · rw [lintegral_add_left m,add_mul]
    exact add_le_add p p'
  rintro x e (i|i)
  · exact (t x e i).trans le_self_add
  exact (t' x e i).trans le_add_self

lemma family (f : ι → Point obs cal d M ε v η k b a₀ → Prop)
    (each : ∀ i, ∀ x, f i x → Bound θ K₁ (f i))
    (sz : ∀ x, u x → (Fintype.card ι:ℝ≥0∞)*K₁ ≤ K)
    (take : ∀ x, u x → ∃ i, f i x) : Bound θ K u := by
  by_cases some : ∃ x, u x
  swap
  · exact empty (fun x h => some ⟨x,h⟩)
  obtain ⟨x,h⟩ := some
  have all (i) : Bound θ K₁ (f i) := by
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
  intro z e q
  obtain ⟨i,a⟩ := take z q
  exact (r i z e a).trans (Finset.single_le_sum (f:=fun j => g j z.record)
    (fun _ _ => bot_le) (Finset.mem_univ i))

lemma invoice (G : Volume.Shell a₀.q → Set (Space a₀))
    (cost : ∀ L, κ * innerLaw (laws w cal A v L a₀.F) (internal a₀) (G L) ≤
      K * Seeds.target θ v a₀)
    (passes : ∀ x, u x → x.cost ≤ κ ∧ x.record ∈ G x.shell) : Bound θ K u := by
  intro L
  let μ := innerLaw (laws w cal A v L a₀.F) (internal a₀)
  let E := toMeasurable μ (G L)
  have m : MeasurableSet E := measurableSet_toMeasurable ..
  refine ⟨E.indicator (fun _ => κ),measurable_const.indicator m,?_,?_⟩
  · rw [lintegral_indicator_const m]
    unfold E μ
    rw [measure_toMeasurable]
    exact cost L
  rintro x rfl h
  rw [indicator_of_mem (subset_toMeasurable μ _ (passes x h).2)]
  exact (passes x h).1

end Bound

end
end CoulombR12.CycleBill
