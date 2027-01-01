import CoulombR12.Short.Charged
import CoulombR12.Short.Select

/-! Conditional estimate on the chosen family, with a single comparison and a single fixed root. The actual witnesses need not admit any measurable selection. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Short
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
variable {q : Sym2 V} {J : SimpleGraph V}
    (plan : Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)
variable {paths : List (Sym2 V)} {Q : Finset (Sym2 V)} {r₂ : ℕ}
    {tag : Sym2 V → Bool} {flag : Bool}
    (f : b.B = Window.canonical F.toDensity)
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)

theorem pay_ordered (cap : 1 ≤ K) (pos : 0 < (n:ℝ))
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
    (order : paths.Pairwise (Tree.before b.G b.tree b.root)) (me : MeasurableSet E)
    (fee : ∀ e ∈ paths, b.Payable ν E e n) :
    Measure.pi ν E ≤ ENNReal.ofReal ((n:ℝ)^(-Tree.reserve * paths.length)) *
      ENNReal.ofReal K^Fintype.card V := by
  have : IsFiniteMeasure (Measure.pi ν) := by infer_instance
  have : BorelSpace (V → RoughPin) := by infer_instance
  have : TopologicalSpace.PseudoMetrizableSpace (V → RoughPin) := by infer_instance
  have : SigmaCompactSpace (V → RoughPin) := by infer_instance
  rw [me.measure_eq_iSup_isCompact]
  refine iSup_le fun S => iSup_le fun sub => iSup_le fun c => ?_
  have h := Tree.ordered order c.isClosed.measurableSet ENNReal.ofReal_ne_top
    (ENNReal.one_le_ofReal.mpr cap) mass (fun e he => fee e he S sub c)
  rw [←ENNReal.ofReal_pow (Real.rpow_nonneg pos.le _),←Real.rpow_natCast,
    ←Real.rpow_mul pos.le] at h
  exact h

def Covers (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (c d D : ℝ) (m : ℕ)
    (U : Frame.Pulses b C n) (e : Sym2 V) (L R M r₀ : ℝ)
    (ν : V → Measure RoughPin) (μ : V → Measure R3) (E : Set (V → RoughPin)) :=
  ∃ v y, e = s(v,y) ∧ Charged F S r₁ u₀ c d D m U v y L R M r₀ ν μ E

include plan f mass in
theorem selected (pick : Selected b.G b.tree b.root Q r₂ tag flag paths)
    (G₀ : SimpleGraph V) (hc : ∀ e ∈ Q, IsPresentChord b.G b.tree G₀ e)
    (me : MeasurableSet E)
    (real : ∀ e ∈ Q, chordCycleLen b.G e ≤ 300 → tag e = flag →
      Covers F S r₁ u₀ c d D m U e L R M r₀ ν μ E) :
    Measure.pi ν E ≤ ENNReal.ofReal ((n:ℝ)^(-Tree.reserve * r₂)) *
      ENNReal.ofReal K^Fintype.card V := by
  rw [←pick.length]
  apply pay_ordered plan.free.cap (zero_lt_one.trans_le plan.free.large)
    mass pick.order me
  intro e t
  obtain ⟨a,k,w⟩ := pick.edge e t
  obtain ⟨v,y,rfl,g⟩ := real e a k w
  obtain ⟨i,j,l,z,p,_⟩ := hc _ a
  rcases Sym2.eq_iff.mp l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g.payable plan f z p k mass
  exact g.payable plan f z.symm (mt SimpleGraph.Adj.symm p) k mass

end
end CoulombR12.Short
