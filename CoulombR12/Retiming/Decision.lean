import CoulombR12.Retiming.Packing

/-! Reserve extra short paths for discarded marks and keep the original long comparison after the phase change. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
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
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : CoulombR3.Section4.Marginal.Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
variable {q : Sym2 V} {J : SimpleGraph V}
    (plan : Short.Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)
variable {paths : List (Sym2 V)} {Q : Finset (Sym2 V)} {r₂ : ℕ}
    {tag : Sym2 V → Bool} {flag : Bool}
    (f : b.B = Window.canonical F.toDensity)
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
variable {V₀ : Set PhasePoint} {G₀ : SimpleGraph V} {v₀ : PhasePoint} {M₀ : ℕ}


open CoulombR12.Short
variable {W₁ : Finset V} {k₁ : ℕ}

def needed (b : Frame V a T) (W₁ : Finset V) (Q : Finset (Sym2 V)) :
    Option Bool → Finset (Sym2 V)
  | none => Q
  | some _ => remaining b W₁ Q

include plan f in
theorem decide_paths (pay : Long.{u} F V₀ C L R M K r₀ n)
    (P : SimpleGraph V) (hr : 0 < r₂) (fan : FanPathBound P M₀)
    (hc : ∀ e ∈ Q, IsPresentChord b.G b.tree P e)
    (few : W₁.card ≤ 2*k₁) (n₁ : 1 ≤ (n:ℝ))
    (size : packK (2*(r₂+k₁)) M₀ ≤ Q.card) (tag : Sym2 V → Bool) :
    ∃ mode : Option Bool, ∀ (z : PhasePoint)
      (U : Frame.Pulses (based b z) C n)
      (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (μ : V → Measure R3) [∀ x, IsProbabilityMeasure (μ x)],
      (∀ x, ν x univ ≤ ENNReal.ofReal K) →
      ∀ E : Set (V → RoughPin), MeasurableSet E →
      Admits F S r₁ u₀ c d D m U (needed b W₁ Q mode) L R M r₀ ν μ E V₀ tag mode →
      Measure.pi ν E ≤ Short.cost K n (Fintype.card V) r₂ := by
  by_cases q : Available b.G b.tree b.root Q (r₂+k₁)
  · obtain ⟨flag,paths,p⟩ := Short.select (discard q few) tag
    refine ⟨some flag,?_⟩
    intro z U ν _ μ _ mass E me admit
    exact (selected (b:=based b z) (U:=U) (μ:=μ) plan f mass p P
      (fun e m => hc e (Finset.mem_filter.mp m).1) me admit).trans
      (Short.compare _ plan.free.cap _ _)
  refine ⟨none,?_⟩
  intro z U ν _ μ _ mass E me admit
  obtain ⟨dom,sup,dyn⟩ := admit
  have a := pay (based b z) U P (show 0 < r₂+k₁ by omega) fan Q hc size q z f rfl
    ν μ mass dom E me sup dyn
  refine a.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le n₁ ?_)) _)
  have p := Tree.pos.trans_le Tree.reserve_base
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_add_right r₂ k₁)
    (neg_nonpos.mpr p.le)


end
end CoulombR12.Retiming
