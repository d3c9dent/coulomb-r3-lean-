import CoulombR12.Incidence.Unique

/-! A stopped comparison need only retain all hard edges meeting the specified vertices. No assumption of disjointness from the path is made. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Incidence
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

variable {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
    {σ : V → Fin n} {P₀ : SimpleGraph V} {b : Frame V a T}
    {w : Targets} {l : Sym2 (Fin n)}
    (h : Stopped F r₁ u₀ D₀ Z Λ w hn hc x)
variable {e₁ e₂ : Sym2 (Fin n)} {j₁ j₂ : Sym2 V} {J : SimpleGraph V} {q : Sym2 V}

structure Trace (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (x : Free n) (b : Frame V a T) (J : SimpleGraph V)
    (σ : V → Fin n) (q : Sym2 V) : Prop where
  injective : Injective σ
  present : IsPresentChord b.G b.tree ((Fan.graph F u₀ B x.val).comap σ) q
  fit : ∀ {i j}, i ∈ b.inside q → J.Adj i j → b.G.Adj i j
  hard : ∀ {i j}, i ∈ b.inside q → J.Adj i j → Hard F u₀ hn hc s(σ i,σ j)

namespace Trace
variable (a₀ : Trace F u₀ hn hc x b J σ q)
include a₀

theorem tree (k : chordCycleLen b.G q ≤ 300) :
    ∃ A : b.G.Subgraph, A.Connected ∧ A.edgeSet.ncard ≤ 300 ∧
      A.verts = ↑(b.inside q) ∧
      ∀ j ∈ A.edgeSet, Sym2.map σ j ∈ (Fan.graph F u₀ B x.val).edgeSet := by
  obtain ⟨A,u,v,t,p⟩ := path a₀.present k
  refine ⟨A,u,v,t,?_⟩
  intro j m
  induction j using Sym2.inductionOn with
  | _ i j => exact p m

include h in
theorem strict (k : chordCycleLen b.G q ≤ 300)
    (m : v ∈ b.inside q) (e : J.Adj v z) (g : Huge F u₀ hn hc s(σ v,σ z)) :
    ∀ i ∈ b.inside q, Monitor.tree (· < ·) F u₀ (labels hn hc) (σ i) B.t₁ := by
  obtain ⟨A,u,t,p,b₀⟩ := a₀.tree k
  obtain ⟨D,w,c,d,f⟩ := attach u (show v ∈ A.verts by rwa [p,Finset.mem_coe]) (a₀.fit m e)
  obtain ⟨R,r,r',y,z',l⟩ := label a₀.injective w b.tree.2
  intro i hi
  refine ⟨R,r,r',by omega,?_,s(σ v,σ z),?_,?_,?_⟩
  · rw [y]
    exact ⟨i,d (by rwa [p,Finset.mem_coe]),rfl⟩
  · rw [z',f]
    exact ⟨s(v,z),Or.inr rfl,rfl⟩
  · change B.N^(1-Monitor.h₀) < Graph.realMass F.base u₀ _ B.t₁
    rw [mass h,h.setup.size]
    exact g
  intro j m n
  rw [z',f] at m
  obtain ⟨l,f,rfl⟩ := m
  rcases f with t|t
  · exact (Incidence.present h (b₀ l t)).2
  exact False.elim (n (congrArg (Sym2.map σ) (show l = s(v,z) from t)))

end Trace

end
end CoulombR12.Incidence
