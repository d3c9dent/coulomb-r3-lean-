import CoulombR12.Comparison.Profiles
import CoulombR12.Comparison.Accuracy

/-! A common threshold for all stopped histories, actual labels, graph settings fixed in advance and all monitor sizes. -/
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

structure Facts (A : Calibration F.base) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) (B : GroupSystem n) : Prop where
  groups : Grouped F (bulkKStar r₁.β) B (bulkStrongGraph B T u₀.A r₁.β)
  contact : Encounters F u₀ B
  edges : profiles A u₀ B

def Controls (A : Calibration F.base) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) (n : ℕ) :=
  ∀ {B : GroupSystem n} {w : Targets} {D₀ Z : ℝ} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
    Stopped F r₁ u₀ D₀ Z Λ w hn hc x →
    Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val →
    r₁.δ' ≤ r₁.p.deltaStar → Graph.Terminal r₁ D₀ Z n → Facts A r₁ u₀ B

theorem controls (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings)
    {A : Calibration F.base} (supply : A.Supply.{0} r₁.β) :
    ∀ᶠ n : ℕ in atTop, Controls A r₁ u₀ n := by
  filter_upwards [stopped_profiles F r₁ u₀ supply,bulk F r₁ u₀,
    present F u₀ (bulkKStar r₁.β)] with n k b u
  intro B w D₀ Z Λ hn hc x h start delta term
  have g := b h start delta term
  exact ⟨g,u (x:=x) h.orbit g,k h start delta term⟩

lemma Facts.separation (f : Facts A r₁ u₀ B) (sn : 0 ≤ B.t₁) (k : strongPin B T u₀ e) (t : ℝ) :
    Passages.Lower (e.hatQ t) (slope A) (B.r e.left e.right) B.t₁ (cell T F.C) :=
  lower (f.edges e k).1 t sn


end
end CoulombR12.Comparison
