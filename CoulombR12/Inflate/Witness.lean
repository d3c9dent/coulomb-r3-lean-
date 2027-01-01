import CoulombR12.Inflate.Close
import CoulombR12.Inflate.Ordinary

/-! Both powers of the actual product are controlled simultaneously by one measurable majorant. -/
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

def upper (U : Frame.Pulses b C N) (pred : V → V) (S : Finset V) (ζ : ℝ) :=
  if ∀ i ∈ S, b.ordinary U.H i then product S (envelope N ζ 1 (gap U pred)) else 0

lemma upper_meas (U : Frame.Pulses b C N) (pred : V → V) (S : Finset V) (ζ : ℝ) :
    Measurable (upper U pred S ζ) := by
  unfold upper
  split
  · exact Finset.measurable_prod _ (fun i _ => (major_meas ..).comp (gap_meas U pred i))
  exact measurable_const

def ratioTree (B : VlasovBackground) (u : Graph.Settings)
    (σ : V → Fin n) (pred : V → V) (S : Finset V) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∏ y ∈ S, ENNReal.ofReal (Graph.ratio B u (labels hn hc s(σ y,σ (pred y))) P.t₁)

structure Witness (B : VlasovBackground) (u : Graph.Settings)
    (σ : V → Fin n) (pred : V → V) (S : Finset V) (U : Frame.Pulses b C n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (p : V → RoughPin) (H : ℝ) : Prop where
  physical : Physical P
  ends : P.t₁ ≤ B.T
  layout : ForceTree.Layout Primitive.full P u b U.H σ
  accurate : ForceTree.Result P hn hc U σ p (Comparison.error n) H
  changed : ∀ i ∈ S, Graph.enlarged B u (labels hn hc s(σ i,σ (pred i))) P.t₁

theorem upper_bound (w : Witness B u σ pred S U₀ hn hc p H)
    (edge : ∀ i ∈ S, b.edge (pred i) i) (eq : B.T = T)
    (zp : 0 < u.ζ) (lo : 0 ≤ min u.κ (10*u.a)) :
    (ratioTree B u σ pred S hn hc)^(5/4:ℝ) ≤ upper U₀ pred S u.ζ p ∧
      ratioTree B u σ pred S hn hc ≤ upper U₀ pred S u.ζ p := by
  have h := w.physical
  have s : Graph.Setup P := ⟨h.zero,by rw [h.size]; exact_mod_cast hn⟩
  have ok (i) (m : i ∈ S) := ordinary s w.ends lo w.layout eq (edge i m) (w.changed i m)
  have d (i) (m : i ∈ S) : σ i ≠ σ (pred i) := by
    apply w.layout.inj.ne
    intro k
    have a := b.increasing (edge i m)
    have r := congrArg b.depth k
    omega
  have v (i) (m : i ∈ S) := domination s h.nn (w.changed i m) zero_le_one
    (near s h.nn h.size w.accurate (w.changed i m) zp (d i m))
  rw [upper,ite_eq_left ok,ratioTree,←ENNReal.prod_rpow_of_nonneg (by norm_num)]
  constructor
  · apply Finset.prod_le_prod
    intro i m
    have l := (v i m).1
    rw [h.size] at l
    exact l
  apply Finset.prod_le_prod
  intro i m
  have l := (v i m).2
  rw [h.size] at l
  exact l

end
end CoulombR12.Inflate
