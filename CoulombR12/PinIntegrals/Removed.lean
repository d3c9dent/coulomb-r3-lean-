import CoulombR12.PinIntegrals.Forest

/-! Displayed integral constants, with the minimal first moment taken over all real centers and σ₀ equal to ν₁/5000. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.PinIntegrals
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 PinEstimates
open CoulombR3.Section1 CoulombR3.Section3 SimpleGraph
open Passages Angles Individual Graph Extraction Dates Sync
open FirstEquality (Gaps)
variable {n k b q : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P : GroupSystem n} {u : Settings} {r : Coordinates.Range}
    {Λ : Finset ℝ} {d M Z c C ε W : ℝ} {e : Sym2 (Fin n)}
    {hn : 3 ≤ n} {H I : Full n} {f : Sym2 (Fin n) → LocalEdge P}
    {a₀ s₀ : ℕ → ℝ} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open Moments Marks
open CoulombR3.Section2.Particles
open Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (common pin both charge regularAt touching edge synchronized pathIntegral)
variable {Q : GroupSystem n} {l : ℕ} {J' : Pins.Request n}
    {a b' K : ℝ} {C₁ : ℝ} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {L : Finset (Sym2 H.verts)} {i : Sym2 H.verts}
    {cal : Calibration B}

theorem least (e : LocalEdge P) (e' : LocalEdge Q) (p : LocalTestParams) :
    regularAt p e e' ↔
      (⨅ x : ℝ, ∫ t in common P Q, |t-x| * PinMoment.sec e e' t) ≤
        (n:ℝ)^(-(p.nu/5000)) := by
  have x : p.chi/5 = p.nu/5000 := by unfold LocalTestParams.chi; ring
  rw [regularAt,x]
  rfl

def Removed (cal : Calibration B) (u : Settings) (r : Coordinates.Range)
    (P Q : GroupSystem n) (a b' : ℝ) :=
  ∀ (e : LocalEdge P) (e' : LocalEdge Q),
    (Graph.total B u e P.t₁ ≤ P.N^(-a) → Graph.total B u e' Q.t₁ ≤ Q.N^(-a) →
      (∫ t in common P Q, PinMoment.sec e e' t) ≤ 4*u.A*Real.log n*(n:ℝ)^(-a)) ∧
    (Graph.total B u e P.t₁ ≤ P.N^b' → Graph.total B u e' Q.t₁ ≤ Q.N^b' →
      (∫ t in common P Q, PinMoment.sec e e' t) ≤ 4*u.A*Real.log n*(n:ℝ)^b' ∧
      (⨅ x : ℝ, ∫ t in common P Q, |t-x| * PinMoment.sec e e' t) ≤ (n:ℝ)^(-(r.p.nu/5000))) ∧
    ((e.dStar u.Tbar).real univ ≤ P.N^(-r.p.a/2) → (e'.dStar u.Tbar).real univ ≤ Q.N^(-r.p.a/2) →
      (∫ t in common P Q, PinMoment.sec e e' t) ≤ 4*(n:ℝ)^(-r.p.a/2)) ∧
    (Isolated B e u.ε → Isolated B e' u.ε → primary e ≤ P.N^(-u.ψ/100) →
      primary e' ≤ Q.N^(-u.ψ/100) → (∫ t in common P Q, PinMoment.sec e e' t) ≤ 4*cal.K3*(n:ℝ)^(-u.ψ/100))

theorem removed (h : Bounds cal u r l k M a b' H hn hc hc' J J' τ) :
    Removed cal u r P Q a b' := by
  intro e f
  obtain ⟨weak,ord,rest⟩ := h.removed e f
  refine ⟨weak,?_,rest⟩
  intro x y
  exact ⟨(ord x y).1,(least e f r.p).mp (ord x y).2⟩

end
end CoulombR12.PinIntegrals
