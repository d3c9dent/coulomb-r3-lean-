import CoulombR12.Graph.Pressure
import CoulombR12.Marks.Transfer

/-! Input and output of the bulk comparison in the R12 stopping system.
The input has no bulk estimates, isolation hypotheses or assumptions
on graph sums at the terminal date itself. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}
variable {r₀ : Settings} {E : Set ℝ}

open SimpleGraph CoulombR3.Section3 CoulombR3.Section3.FirstEquality Sync
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {Z D₀ : ℝ}
    {f : Sym2 (Fin n) → LocalEdge P} {r : Coordinates.Range}

universe u

structure Start (B : VlasovBackground) (r : Coordinates.Range) (Cp ψ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B n Ω) (w : Ω) : Prop where
  state : ∀ i : Fin n, ‖(S.Z i w).1‖ + ‖(S.Z i w).2‖ ≤ B.C0
  sep : ∀ i j : Fin n, i ≠ j → (1 : ℝ) / n ≤ ‖(S.Z i w).1 - (S.Z j w).1‖
  probe : probeGood S (bulkKStar r.β) Cp (dyadicScaleCount n r.γ) (dyadicScaleList n r.γ) w
  gap : ∀ i j : Fin n, i ≠ j → valid (n:ℝ) ψ (S.Z i w) (S.Z j w)

structure Past (B : VlasovBackground) (r : Coordinates.Range) (u : Settings)
    (D Z : ℝ) (Λ : Finset ℝ) (P : GroupSystem n) : Prop where
  tests : Before B P u.Tbar u.A u.ψ u.ε Λ
  graphs : ∃ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    ∀ v ∈ Ico 0 P.t₁, ¬ cross r B u D Z hn (labels hn hc) v
  localSafe : ∀ v ∈ Ico 0 P.t₁, PrefixMass.Safe P r.p B.T u.Tbar u.A v

structure InPlace (B : VlasovBackground) (r : Coordinates.Range) (u : Settings)
    (Cp D Z : ℝ) (Λ : Finset ℝ) (P : GroupSystem n) : Prop extends Past B r u D Z Λ P where
  sample : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (S : CharacteristicSample B n Ω)
    (w : Ω) (s : ℝ), IsPhysicalSystem B S w s P ∧ Start B r Cp u.ψ S w

theorem start_ok (hp : IsPhysicalSystem B S w s P) (z : Start B r C ψ S w) (e : LocalEdge P) :
    ordinary ψ e := by
  rw [ordinary,init hp,init hp,hp.2.2.2.2.1]
  exact z.gap _ _ e.property.1.ne

structure Output (cal : Calibration B) (r : Coordinates.Range) (u : Settings)
    (C C' : ℝ) (Λ : Finset ℝ) (P : GroupSystem n) : Prop where
  priorData : Marks.Prefix.{u} cal P r.β r.γ u.A C u.Tbar u.ψ Λ r.p
  actual : ∀ i, bulkTrueBounds P P.t₁ i C'
  graph : Physical r B u P
  iso : ∀ e : LocalEdge P, marked B u.ψ e → Isolated B e u.ε

theorem of_past (r : Coordinates.Range) (delta : r.δ' ≤ r.p.deltaStar) (cal : Calibration B)
    (u : Settings) (bound : u.Tbar ≤ 1) (tol : u.ε = cal.tol)
    (tiny : u.ψ < 1/1000) (g : r.γ < u.ψ/2) (cp : 0 < C) {D Z : ℝ} (Λ : Finset ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ᶠ n : ℕ in atTop, Terminal r D Z n → ∀ {P : GroupSystem n},
        InPlace.{u} B r u C D Z Λ P → Output.{u} cal r u C₁ C₂ Λ P := by
  obtain ⟨C₁,C₂,a,b,n₀,q⟩ := proposition_bulk_proof.{u} B r.β r.γ r.hβ r.hβγ r.hγ r.C r.hC
    u.A u.ap C cp
  refine ⟨C₁,C₂,a,b,?_⟩
  filter_upwards [eventually_ge_atTop n₀,
    all_isolated.{u} (Tbar:=u.Tbar) (Λ:=Λ) B r.β u.pp tiny g a.le u.ap u.ep]
    with n leN iso term P H
  obtain ⟨Ω,inst,S,w,s,hp,z⟩ := H.sample
  obtain ⟨hn,hc,x⟩ := H.graphs
  have p := (at_first hp delta term H.tests x).2.2
  obtain ⟨size,group,rem,tru⟩ := q n leN S w s P hp z.state z.sep z.probe p.tree p.arms
  have h : Data B S w s P r.β r.γ u.A C₁ u.Tbar :=
    ⟨hp,u.ap,u.tp,bound,a.le,size,group,fun i U e t ht => rem i U e t ht.1 ht.2⟩
  refine ⟨⟨⟨Ω,inst,S,w,s,h⟩,start_ok hp z,tol ▸ H.tests,?_,p.pairs⟩,
    by rw [hp.2.2.2.1]; exact tru,p,iso h H.tests⟩
  exact PrefixMass.first_tests H.tests.h0 B.hT H.tests.three H.tests.pos H.localSafe

end Passages.Graph
end
end CoulombR12
