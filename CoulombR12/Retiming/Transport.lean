import CoulombR12.Retiming.Packing
import CoulombR12.Retiming.Fees

/-! Transfer a collision test without changing any short path variables and preserve full-comparison support. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type u} [Fintype V] [DecidableEq V] {a T C : ℝ} {n : ℕ}
    {b : Frame V a T} {U : Frame.Pulses b C n}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

variable (r : Equivalent U A (Schedule.direct M) p q)
    {Q : Finset (Sym2 V)} {L R : ℝ} {Z : Set PhasePoint}

open Passages
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open Returns (Weights Threshold)
open Passages.Angles (Calibration)
variable {F : FlowData a T} {w₀ : Coordinates.Range} {u₀ : Graph.Settings}
    {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {x₀ : CoulombR3.Section4.Marginal.Free n} {σ : V → Fin n}
    {W : Weights} {s₀ : Threshold W (Initial.law F.extended)}
    {cal : Calibration F.base} {Λ : Finset ℝ} {K K₀ K₁ D₀ d₁ c r₀ : ℝ}
    {m M₀ r₁ k : ℕ} {μ : V → Measure R3} {E : Set (V → RoughPin)}
    {J J₀ : SimpleGraph V} {u₁ : PhasePoint} {Q₀ : Finset (Sym2 V)}
    {anchor : (V → RoughPin) → Icc (-a) T}
    {Z₀ : Set ((V → RoughPin) × PhasePoint)}
variable (clean₀ : avoid b M s(x,y))

namespace Equivalent
include r clean₀

lemma unchanged (h : b.free s(x,y) i) : q i = A.pins p i :=
  (r.fixed i (clean₀ _ h)).symm.trans (A.fixed p (clean₀ _ h)).symm

include d

lemma incident (t : Short.Incident F u₀ hn hc x₀ U σ (A.pins p) x y L R) :
    Short.Incident F u₀ hn hc x₀ U σ q x y L R := by
  refine ⟨t.trace,t.huge,t.chord,?_,fun i h => r.bound d (t.speed i h),?_,?_⟩
  · intro i h v m
    change dist ((frame U q).run q i v) _ ≤ _
    rw [r.paths d]
    exact t.accuracy i h v m
  · intro i h; rw [r.unchanged clean₀ h]; exact t.pins i h
  intro i j a e u; rw [r.unchanged clean₀ u]; exact t.scale i j a e u

lemma ordinary (t : Short.Ordinary F u₀ hn hc U σ (A.pins p) x y L R) :
    Short.Ordinary F u₀ hn hc U σ q x y L R := by
  refine ⟨t.ne,t.chord,?_,fun i h => r.bound d (t.speed i h),?_⟩
  · intro i h v m
    change dist ((frame U q).run q i v) _ ≤ _
    rw [r.paths d]
    exact t.accuracy i h v m
  intro i h; rw [r.unchanged clean₀ h]; exact t.pins i h

end Equivalent

structure Bounded (U : Frame.Pulses b C n) (p : V → RoughPin) (L : ℝ) : Prop where
  start : ∀ i, (frame U p).initial p i ∈ closedBall 0 L
  speed : ∀ i, (frame U p).Bound p i L

include r d in
lemma Equivalent.bounded (h : Bounded U (A.pins p) L) : Bounded U q L :=
  ⟨fun i => (r.start d i).symm ▸ h.start i,fun i => r.bound d (h.speed i)⟩

include r d in
lemma Equivalent.support (i : V) (valid : ∀ j ∈ M, (p j).1 ∈ Icc (-a) T)
    (h : Short.Support U Z (2*L) (A.pins p) i) (g : Bounded U (A.pins p) L) :
    Short.Support U Z (2*L) q i := by
  refine ⟨?_,(r.start d i).symm ▸ h.2⟩
  by_cases v : i ∈ M
  · have time := (r.dates i) ▸ valid i v
    have m : b.edge (treeParent b.G b.tree b.root i (d.down i v)) i := ⟨_,rfl⟩
    have k := r.bounded d g
    have t : (tick (frame U q) (q i).1).val = (q i).1 := tick_eq _ time
    refine ⟨time,?_⟩
    rw [←offset (b:=frame U q) m,t,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (k.speed i _ time) (k.speed _ _ time))
  rw [←r.fixed i v,←A.fixed p v]
  exact h.1

end
end CoulombR12.Retiming
