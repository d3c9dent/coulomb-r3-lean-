import CoulombR12.Comparison.Witness
import CoulombR12.Comparison.Signed
import CoulombR12.Passages.Large

/-! All hard edges on a stopped prefix have the local profile. The proof uses the original bulk estimate and the first three physical tests at the endpoint. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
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

def strongPin (B : GroupSystem n) (T : ℝ) (u₀ : Graph.Settings) (e : LocalEdge B) :=
  B.N ^ (7/10:ℝ) < Marks.weight e T u₀.Tbar u₀.A

def profiles (A : Calibration F.base) (u₀ : Graph.Settings) (B : GroupSystem n) :=
  ∀ e : LocalEdge B, strongPin B T u₀ e → A.Applies e ∧
    Individual.Isolated F.base e A.tol ∧ Individual.signal F.base e B.t₁ ≤ B.N ^ (-(3/10:ℝ))

theorem stopped_profiles (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings)
    {A : Calibration F.base} (supply : A.Supply.{0} r₁.β) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {w : Targets} {D₀ Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F r₁ u₀ D₀ Z Λ w hn hc x →
      Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val →
      r₁.δ' ≤ r₁.p.deltaStar → Graph.Terminal r₁ D₀ Z n → profiles A u₀ B := by
  obtain ⟨J,_,p,_,k,z⟩ := proposition_bulk_proof.{0} F.base r₁.β r₁.γ
    r₁.hβ r₁.hβγ r₁.hγ r₁.C r₁.hC u₀.A u₀.ap r₁.c r₁.hc
  obtain ⟨l,b⟩ := Individual.large.{0} F.base (β:=r₁.β) (γ:=r₁.γ) r₁.p
    (by linarith [r₁.hγ]) u₀.ap u₀.tp p.le A.ep
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop l] with
    n i j B w D₀ Z Λ hn hc x h start delta term
  have data := (h.endpoint delta term).2.2
  obtain ⟨f,g,m,_⟩ := z _ i (trial F.extended n) x.val B.t₁ B h.orbit start.state start.sep
    start.probe data.tree data.arms
  have a := h.local_end 0 (Nat.zero_le _)
  rw [Scales.initial r₁] at a
  have phys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := h.orbit
  obtain ⟨iso,_,large⟩ := b j phys ⟨f,g,fun v U k t ht => m v U k t ht.1 ht.2⟩
    ⟨a.weight,a.slow,a.spread⟩ data.pairs
  intro e he
  have le : 2*r₁.p.lam ≤ 7/10 := by linarith [r₁.hz,r₁.hu']
  have nn : 1 ≤ B.N := by linarith [h.setup.n₃]
  have u := iso e ((Real.rpow_le_rpow_of_exponent_le nn le).trans he.le)
  exact ⟨supply phys g e u,u,large _ he⟩


end
end CoulombR12.Comparison
