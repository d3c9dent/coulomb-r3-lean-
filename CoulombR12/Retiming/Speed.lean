import CoulombR12.Retiming.Tests
import CoulombR12.Integrals.Select

/-! Support for both choices of matching after resetting the root phase. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type} [Fintype V] [DecidableEq V] {a T C : ℝ} {n : ℕ}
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

variable {E' : Set (V → RoughPin)} {Z₁ : Set ((V → RoughPin) × PhasePoint)}
    {mode : Option Bool} {tag : Sym2 V → Bool} {H₁ H₂ H₃ H₄ : ℝ}


open Returns Integrals ForceTree Rays Comparison
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {J₂ : SimpleGraph V}
    (lim : Limits F cal w₀ u₀ Λ C H₁ H₂ H₃ H₄ n)
    (field : b.B = Window.canonical F.toDensity)
    (whole : Laws b J (fun _ => True) C K₀ 3 F n ν μ)
    (ws : Witnesses F s₀ w₀ u₀ Λ c d₁ D₀ m H₁ H₂ H₃ H₄ n b J J₂ Q
      (remaining b S Q) anchor Z₁)
    (down : ∀ i ∈ M, 0 < b.G.dist b.root i)
    (weak : ∀ i ∈ M, b.ordinary J i)

include lim field ws in
theorem full_bound (j : Matching J) (z : PhasePoint)
    (p : V → RoughPin) (e : p ∈ Short.fiber (pulses b C n J j) anchor Z₁ z) :
    Bounded (Short.lift (pulses b C n J j) z) p (Primitive.cap F C) := by
  let U := pulses b C n J j
  obtain ⟨B,hn,hc,x,σ,s⟩ := ws p (Short.toAnchor U anchor p z) e
  have t : Root B (pulses (Short.based b z) C n J j) σ p := s.back U rfl
  have v := (s.fine (z₀:=z)).all
  have g := ForceTree.result (b:=Short.based b z) lim field v t (ε:=error n) (.inl ⟨rfl,rfl⟩)
  refine ⟨fun i => ?_,g.dyn.bound⟩
  rw [mem_closedBall,dist_zero_right]
  exact g.dyn.start i

include lim field ws in
theorem upper_bound (j : Matching J₂) (z : PhasePoint)
    (p : V → RoughPin) (e : p ∈ Short.fiber (pulses b C n J₂ j) anchor Z₁ z) :
    Bounded (Short.lift (pulses b C n J₂ j) z) p (Primitive.cap F C) := by
  let U := pulses b C n J₂ j
  obtain ⟨B,hn,hc,x,σ,s⟩ := ws p (Short.toAnchor U anchor p z) e
  have t : Root B (pulses (Short.based b z) C n J₂ j) σ p := s.back U rfl
  have v := (s.fine (z₀:=z)).upperHistory
  have g := ForceTree.result (b:=Short.based b z) lim field v t (ε:=Route.coarse n) (.inr ⟨rfl,rfl⟩)
  refine ⟨fun i => ?_,g.dyn.bound⟩
  rw [mem_closedBall,dist_zero_right]
  exact g.dyn.start i

include lim field whole ws down weak in
theorem pick (non : Z₁.Nonempty) (mode : Option Bool) :
    ∃ U : Frame.Pulses b C n,
      Free U M ∧ (∀ p z, (p,z) ∈ Z₁ → Short.toZero U anchor p z ∈ region F C) ∧
      ∀ z ∈ region F C, (∀ p ∈ Short.fiber U anchor Z₁ z,
          Bounded (Short.lift U z) p (Primitive.cap F C)) ∧
        Short.Admits F s₀ w₀ u₀ c d₁ D₀ m (Short.lift U z) (needed b S Q mode)
          (Primitive.cap F C) (window F C) K₀ 3 ν μ
          (Short.fiber U anchor Z₁ z) (region F C) (tags b J₂) mode := by
  obtain ⟨j,k⟩ := ws.matching non
  cases mode with
  | none =>
    refine ⟨pulses b C n J j,⟨down,weak⟩,ws.main lim field j,?_⟩
    intro z _
    exact ⟨full_bound lim field ws j z,fun i => whole.density j i trivial,
      fun p h => (ws.long lim field j z p h).1,fun p h => (ws.long lim field j z p h).2⟩
  | some flag =>
    cases flag with
    | true =>
      refine ⟨pulses b C n J j,⟨down,weak⟩,ws.main lim field j,?_⟩
      intro z _
      refine ⟨full_bound lim field ws j z,?_⟩
      intro q
      induction q using Sym2.inductionOn with
      | _ i k =>
        intro e _ tag
        have a : Touch b J₂ s(i,k) := of_decide_eq_true tag
        exact ⟨i,k,rfl,ws.hot lim field whole (fun _ _ => trivial) e j z a⟩
    | false =>
      have sub : J₂ ≤ J := by
        obtain ⟨⟨p,z⟩,t⟩ := non
        obtain ⟨_,_,_,_,_,g⟩ := ws p z t
        exact g.both.sub
      refine ⟨pulses b C n J₂ k,⟨down,fun i h r v => weak i h r (sub v)⟩,ws.upper lim field k,?_⟩
      intro z _
      refine ⟨upper_bound lim field ws k z,?_⟩
      intro q
      induction q using Sym2.inductionOn with
      | _ i o =>
        intro e _ tag
        have a : ¬Touch b J₂ s(i,o) := of_decide_eq_false tag
        exact ⟨i,o,rfl,ws.cold lim field whole (fun _ _ => trivial) e k z a⟩

end
end CoulombR12.Retiming
