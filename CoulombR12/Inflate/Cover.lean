import CoulombR12.Inflate.Theorem

/-! A single measurable majorant covers all choices of the changed edges. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}
open Route
open scoped Interval
variable {V : Type} [Fintype V] [DecidableEq V] {v y z : V} {p : V → RoughPin}
    {b : Frame V a T} {U : Frame.Pulses b C N} {pred : V → V} {S : Finset V}
open CoulombR3.Section3.Orbit Sync
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {σ : V → Fin n} {i₁ j₁ : Fin n}
    {U₀ : Frame.Pulses b C n} {H : ℝ} {F : FlowData a T}

def cover (U : Frame.Pulses b C N) (pred : V → V) (s : Finset V)
    (ζ : ℝ) (p : V → RoughPin) := ∑ t ∈ s.powerset, upper U pred t ζ p

lemma cover_meas (U : Frame.Pulses b C N) (pred : V → V) (s : Finset V) (ζ : ℝ) :
    Measurable (cover U pred s ζ) := Finset.measurable_sum _ fun _ _ => upper_meas ..

def revised (B : VlasovBackground) (u : Graph.Settings)
    (σ : V → Fin n) (pred : V → V) (S : Finset V) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  S.filter (fun i => Graph.enlarged B u (labels hn hc s(σ i,σ (pred i))) P.t₁)

theorem cover_bound
    (w : Witness B u σ pred (revised B u σ pred S hn hc) U₀ hn hc p H)
    (unmarked : ∀ i ∈ S, ¬Marks.marked B u.ψ (labels hn hc s(σ i,σ (pred i))))
    (edge : ∀ i ∈ S, b.edge (pred i) i) (eq : B.T = T)
    (zp : 0 < u.ζ) (lo : 0 ≤ min u.κ (10*u.a)) :
    (ratioTree B u σ pred S hn hc)^(5/4:ℝ) ≤ cover U₀ pred S u.ζ p ∧
      ratioTree B u σ pred S hn hc ≤ cover U₀ pred S u.ζ p := by
  have h := w.physical
  have s : Graph.Setup P := ⟨h.zero,by rw [h.size]; exact_mod_cast hn⟩
  have sub : revised B u σ pred S hn hc ⊆ S := Finset.filter_subset .. 
  have k : ratioTree B u σ pred (revised B u σ pred S hn hc) hn hc =
      ratioTree B u σ pred S hn hc := by
    refine Finset.prod_subset sub fun i hi nh => ?_
    rw [unchanged s h.nn (unmarked i hi) (fun r => nh (Finset.mem_filter.mpr ⟨hi,r⟩)),
      ENNReal.ofReal_one]
  obtain ⟨a,d⟩ := upper_bound w (fun i hi => edge i (sub hi)) eq zp lo
  have z : upper U₀ pred (revised B u σ pred S hn hc) u.ζ p ≤ cover U₀ pred S u.ζ p :=
    Finset.single_le_sum (f:=fun t => upper U₀ pred t u.ζ p) (fun _ _ => bot_le)
      (Finset.mem_powerset.mpr sub)
  rw [←k]
  exact ⟨a.trans z,d.trans z⟩

end
end CoulombR12.Inflate
