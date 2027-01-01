import CoulombR12.PinEstimates.Theorem

/-! Any admissible choice of the two exponents for a synchronized stage. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinEstimates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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

/-- A single arbitrary intervening stage. The same lower and upper
separations as in the argument suffice. No membership in a predefined
list of cycle triples is used here. -/
theorem single_stage (supply : cal.Supply.{0} r.β) (sl : Dates.Slots r Λ d)
    (k : ℕ) (hl : l ≤ r.g) (lo : 10*d < a) (xy : a < b') (hi : b' < (Scales.params r l).chi/10000) :
    ∀ᶠ M : ℝ in atTop, ∀ u : Settings, u.ε = cal.tol → u.ψ < 1/1000 →
    r.γ < u.ψ/2 → r.p.nu < u.ψ/10^8 → a ≤ min u.κ (10*u.a) →
    ∀ C₁ : ℝ, 0 < C₁ → ∀ᶠ n : ℕ in atTop,
      Claims cal r u Λ C₁ d M k n l a b' := by
  filter_upwards [prepare supply sl] with M m u tol narrow gam fine room C₁ cp
  have ap : 0 < a := by linarith [sl.sizes.1]
  have hb : b' ≤ r.p.nu := by
    unfold LocalTestParams.chi at hi
    linarith [Moments.smaller r l,r.p.hnu_pos]
  obtain ⟨p,q,_⟩ := Outer.bound cal u M
  filter_upwards [m.2 u tol narrow gam fine C₁ cp,
    Moments.lane cal u tol sl fine m.1 l hl,
    Moments.limits cal u (Scales.params r l) k p q ap (le_min_iff.mp room) lo (xy.trans hi),
    Moments.comparison cal u r ⟨fine,by linarith⟩] with n ready lane lm comp
  intro P Q hn hc hc' x y tx ty H J J' τ b q Z a v
  exact estimates (lane (ready x) tx) (lane (ready y) ty) comp hb lm a v

end
end CoulombR12.PinEstimates
