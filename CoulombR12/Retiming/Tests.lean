import CoulombR12.Retiming.Transport
import CoulombR12.Retiming.Decision

/-! Pass the long and short tests through a common change of time. -/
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

def Carries (U : Frame.Pulses b C n) (A : Schedule M) (E E' : Set (V → RoughPin)) :=
  ∀ q ∈ E', ∃ p, A.pins p ∈ E ∧ (∀ j ∈ M, (p j).1 ∈ Icc (-a) T) ∧
    Equivalent U A (Schedule.direct M) p q

variable (carry : Carries U A E E') (sub : M ⊆ S)
    (speed : ∀ p ∈ E, Bounded U p L)

include d carry clean₀ in
lemma charged (v : Short.Charged F s₀ w₀ u₀ c d₁ D₀ m U x y L R K₀ r₀ ν μ E) :
    Short.Charged F s₀ w₀ u₀ c d₁ D₀ m U x y L R K₀ r₀ ν μ E' := by
  refine ⟨v.1,?_⟩
  rcases v.2 with ⟨inv,f⟩|⟨cold,f⟩
  · left
    refine ⟨inv,?_⟩
    intro q m
    obtain ⟨p,t,_,r⟩ := carry q m
    obtain ⟨B,h,c,x,i,e,w⟩ := f _ t
    exact ⟨B,h,c,x,i,e,r.incident d clean₀ w⟩
  right
  refine ⟨cold,?_⟩
  intro q m
  obtain ⟨p,t,_,r⟩ := carry q m
  obtain ⟨B,h,c,x,i,e,w⟩ := f _ t
  exact ⟨B,h,c,x,i,e,r.ordinary d clean₀ w⟩

include d carry sub speed in
theorem transfer (v : Short.Admits F s₀ w₀ u₀ c d₁ D₀ m U (needed b S Q mode)
      L (2*L) K₀ r₀ ν μ E Z tag mode) :
    Short.Admits F s₀ w₀ u₀ c d₁ D₀ m U (needed b S Q mode)
      L (2*L) K₀ r₀ ν μ E' Z tag mode := by
  cases mode with
  | none =>
    obtain ⟨den,g,j⟩ := v
    refine ⟨den,?_,?_⟩
    · intro q m i
      obtain ⟨p,t,h,r⟩ := carry q m
      exact r.support d i h (g _ t i) (speed _ t)
    intro q m
    obtain ⟨p,t,_,r⟩ := carry q m
    exact r.dynamics d (j _ t)
  | some flag =>
    intro e m c t
    obtain ⟨x,y,rfl,w⟩ := v e m c t
    have h : avoid b M s(x,y) := fun i j f => clean (b:=b) (S:=S) (Q:=Q) m i j (sub f)
    exact ⟨x,y,rfl,charged d h carry w⟩

include d carry speed in
lemma confined (lo : a ≤ 1) (hi : T ≤ 1) (pos : 0 < L) (q : V → RoughPin)
    (m : q ∈ E') (i : V) (e : i ∈ M) : (q i).2 ∈ box (2*L) := by
  obtain ⟨p,t,_,r⟩ := carry q m
  have m := r.bounded d (speed _ t)
  exact relative lo hi pos (b:=frame U q) (y:=i) (x:=treeParent b.G b.tree b.root i (d.down i e))
    ⟨d.down i e,rfl⟩ m.start m.speed

end
end CoulombR12.Retiming
