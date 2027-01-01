import CoulombR12.Primitive.Level

/-! The strong-neighbour remainder and the trace of every omitted neighbour on the same history. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}

def near (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (T : ℝ) (B : GroupSystem n)
    (i : Fin n) := bulkStrongNeighbors (bulkStrongGraph B T u₀.A r₁.β) i

lemma mem_near : j ∈ near r₁ u₀ T B i ↔
    i ≠ j ∧ B.N^r₁.β < bulkWeight B T u₀.A i j := by
  simp only [near,bulkStrongNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

structure Accurate (l : Level) (F : FlowData a T) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) (B : GroupSystem n) : Prop where
  rem : ∀ i, ∀ t ∈ Icc 0 B.t₁, ‖bulkRemainderIntegral F.base B i
    (near r₁ u₀ T B i) t‖ ≤ price l n
  card : ∀ i, (near r₁ u₀ T B i).card < 2*bulkK0 r₁.β
  trace : ∀ i j, i ≠ j → bulkWeight B T u₀.A i j ≤ B.N^l.threshold →
    ∀ t ∈ Icc 0 B.t₁, B.I_int i j (Icc 0 t) ≤ price l n

theorem accurate (l : Level) (F : FlowData a T) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {w : Targets}
      {D₀ Z : ℝ} {Λ : Finset ℝ} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F r₁ u₀ D₀ Z Λ w hn hc x →
      Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val →
      r₁.δ' ≤ r₁.p.deltaStar → Graph.Terminal r₁ D₀ Z n →
      Accurate l F r₁ u₀ B ∧ ∀ i, bulkTrueBounds B B.t₁ i D := by
  obtain ⟨J,D,p,q,k,z⟩ := proposition_bulk_proof.{0} F.base r₁.β r₁.γ
    r₁.hβ r₁.hβγ r₁.hγ r₁.C r₁.hC u₀.A u₀.ap r₁.c r₁.hc
  have loss : r₁.γ < 1/2-l.loss := by linarith [r₁.hγ,l.max]
  refine ⟨D,q,?_⟩
  filter_upwards [eventually_ge_atTop k,Restoration.bulk_middle loss p,
    trace_light l (bulkTraceConst_pos F.base r₁.β) u₀.ap] with
    n h₀ m b B w D₀ Z Λ hn hc x h start delta term
  have data := (h.endpoint delta term).2.2
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := h.orbit
  obtain ⟨co,groups,rem,trueB⟩ := z _ h₀ (trial F.extended n) x.val B.t₁ B sys start.state
    start.sep start.probe data.tree data.arms
  have a := isBulkAdmissible_bulkStrongNeighbors _ r₁.β r₁.hβ co
  refine ⟨⟨?_,fun i => (a i).2.2,?_⟩,trueB⟩
  · intro i t ht
    have u := m t (ht.2.trans (sys.2.1.trans F.base.hT_le_one))
    rw [Restoration.R,show -(1/2:ℝ)+(1/2-l.loss) = -l.loss by ring] at u
    exact (rem i _ (a i) t ht.1 ht.2).trans u
  intro i j ne k t ht
  apply (localPair_trace_of_bulk sys hn u₀.ap groups ne ht).2.trans
  rw [h.setup.size] at k ⊢
  exact b _ k

end
end CoulombR12.Primitive
