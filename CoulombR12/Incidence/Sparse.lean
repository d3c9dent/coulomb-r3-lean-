import CoulombR12.Incidence.Trace

/-! Both incident edges meet the same actual stopping tree. The proof includes edges outside the path and edges repeated by attachment. -/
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


include h in
lemma spare (e : Hard F u₀ hn hc l) :
    (n:ℝ)^(-2*Monitor.α₀) ≤ Graph.sums F.base u₀ (labels hn hc) B.t₁ l := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (Real.rpow_le_rpow_of_exponent_le a
    (by norm_num [Monitor.α₀] : -2*Monitor.α₀ ≤ 7/10)).trans (lower h e)

namespace Trace
variable (a₀ : Trace F u₀ hn hc x b J σ q)
include a₀
include h

theorem same (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (k : chordCycleLen b.G q ≤ 300)
    (m : v ∈ b.inside q) (e : J.Adj v z) (m' : y ∈ b.inside q) (e' : J.Adj y o) :
    s(v,z) = s(y,o) := by
  obtain ⟨A,u,t,p,b₀⟩ := a₀.tree k
  obtain ⟨D,u₁,c₁,d,f₁⟩ := attach u (show v ∈ A.verts by rwa [p,Finset.mem_coe]) (a₀.fit m e)
  obtain ⟨D',u₂,c₂,_,f₂⟩ :=
    attach u₁ (d (show y ∈ A.verts by rwa [p,Finset.mem_coe])) (a₀.fit m' e')
  obtain ⟨R,r,r',_,z',l⟩ := label a₀.injective u₂ b.tree.2
  have a := a₀.hard m e
  have a' := a₀.hard m' e'
  rw [f₂,f₁] at z'
  apply Sym2.map.injective a₀.injective
  apply unique h delta term R r r' (by omega) _ _ _ a a'
  · intro j m
    rw [z'] at m
    obtain ⟨f,w,rfl⟩ := m
    rcases w with (w|w)|w
    · exact (Incidence.present h (b₀ _ w)).1
    · rw [show f = s(v,z) from w]
      exact spare h a
    rw [show f = s(y,o) from w]
    exact spare h a'
  · rw [z']
    exact ⟨s(v,z),Or.inl (Or.inr rfl),rfl⟩
  rw [z']
  exact ⟨s(y,o),Or.inr rfl,rfl⟩

theorem sparse (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (k : chordCycleLen b.G q ≤ 300) : b.Sparse J q := by
  refine ⟨a₀.fit,?_⟩
  intro v z y m e m' ne ne' o e'
  rcases Sym2.eq_iff.mp (a₀.same h delta term k m e m' e') with p|p
  · exact ne p.1.symm
  exact ne' p.2.symm

end Trace

end
end CoulombR12.Incidence
