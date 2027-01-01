import CoulombR12.Inflate.Distance
import CoulombR12.ForceTree.Result
import CoulombR12.Graph.Compare

/-! An increased edge cannot be an incident hard pin in either comparison. -/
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

lemma small (s : Graph.Setup P) (stop : P.t₁ ≤ B.T)
    (ne : i₁ ≠ j₁) (lo : 0 ≤ min u.κ (10*u.a))
    (h : Graph.enlarged B u (labels hn hc s(i₁,j₁)) P.t₁) :
    bulkWeight P B.T u.A i₁ j₁ ≤ 1 := by
  let e := labels hn hc s(i₁,j₁)
  have v₀ : 0 ≤ Graph.toll P.N e.initialScale u.κ u.a := by
    unfold Graph.toll
    split
    · exact lo.trans (min_le_left ..)
    exact lo.trans (min_le_right ..)
  have x : bulkWeight P B.T u.A i₁ j₁ = Marks.weight e B.T u.Tbar u.A :=
    Graph.reads s stop u hn hc _ _ ne
  rw [x,←s.real_end B u e]
  exact (Graph.retain ..).trans ((rare h).2.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [s.n₃]) (neg_nonpos.mpr v₀)))

theorem ordinary (s : Graph.Setup P) (stop : P.t₁ ≤ B.T)
    (lo : 0 ≤ min u.κ (10*u.a)) {l : Primitive.Level}
    (layout : ForceTree.Layout l P u b U.H σ) (eq : B.T = T)
    (a : b.edge (pred y) y)
    (h : Graph.enlarged B u (labels hn hc s(σ y,σ (pred y))) P.t₁) :
    b.ordinary U.H y := by
  obtain ⟨p,r⟩ := a
  intro j h'
  have adj : U.H.Adj y (pred y) := by rw [←r]; exact h'.symm
  have w := small s stop (layout.inj.ne adj.ne) lo h
  rw [eq] at w
  exact (layout.kept adj).not_ge (w.trans (Real.one_le_rpow (by linarith [s.n₃])
    (by linarith [l.hard] : 0 ≤ l.threshold)))

end
end CoulombR12.Inflate
