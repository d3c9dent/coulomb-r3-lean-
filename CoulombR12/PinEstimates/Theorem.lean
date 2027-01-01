import CoulombR12.PinEstimates.Bounds
import CoulombR12.Ordering.Limits

/-! C₁₁ is chosen uniformly before the amplitude. All three estimates hold at each stage on the same N tail. -/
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

/-- All terms in the three conclusions are quantified over the actual
pair of histories, graph and requests. No agreement is imposed on other
angular edges or on the prescribed sets. -/
def Claims (cal : Calibration B) (r : Coordinates.Range) (u : Settings) (Λ : Finset ℝ)
    (C₁ d M : ℝ) (k n l : ℕ) (a b' : ℝ) :=
  ∀ {P Q : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0},
    Marks.Prefix.{0} cal P r.β r.γ u.A C₁ u.Tbar u.ψ Λ r.p →
    Marks.Prefix.{0} cal Q r.β r.γ u.A C₁ u.Tbar u.ψ Λ r.p →
    NoStrictPhysicalLocalTests P (Scales.params r l) B.T u.Tbar u.A →
    NoStrictPhysicalLocalTests Q (Scales.params r l) B.T u.Tbar u.A →
    ∀ {H : Full n} {J J' : Pins.Request n} {τ : Pins.Times n} {b q : ℕ} {Z : ℝ},
    Draw cal u r l k b d M Z H hn hc J τ → Draw cal u r l k q d M Z H hn hc' J' τ →
    Bounds cal u r l k M a b' H hn hc hc' J J' τ

variable (supply : cal.Supply.{0} r.β) (sl : Dates.Slots r Λ d)
include supply sl

/-- C₁₁ can be fixed uniformly before the amplitude A₀. -/
theorem prepare :
    ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ ∀ u : Settings, u.ε = cal.tol → u.ψ < 1/1000 →
    r.γ < u.ψ/2 → r.p.nu < u.ψ/10^8 → ∀ C₁ : ℝ, 0 < C₁ →
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n},
      Marks.Prefix.{0} cal P r.β r.γ u.A C₁ u.Tbar u.ψ Λ r.p → Ready cal u r.p Λ d M P := by
  have v := r.p.hlam_lt
  norm_num at v
  have tiny : d < 1/3 := by linarith [sl.less,r.p.hnu_lt]
  filter_upwards [eventually_ge_atTop (1:ℝ),Dates.fees cal sl.sizes.1 tiny] with M hm pay
  refine ⟨hm,?_⟩
  intro u tol narrow gam fine C₁ cp
  exact WordBounds.ready_at B u r supply tol ⟨fine,by linarith⟩ narrow gam cp
    sl.support sl.member sl.sizes.1 sl.less pay

/-- Lemma l:pinmoments, simultaneously at every slot and every stage.
The only constant in the forest estimate other than numerical constants
is 4 * Moments.constant cal M. All stages use the same M. -/
theorem lemma_pinmoments (k : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ u : Settings, u.ε = cal.tol → u.ψ < 1/1000 →
    r.γ < u.ψ/2 → r.p.nu < u.ψ/10^8 → Scales.maximum r ≤ min u.κ (10*u.a) →
    ∀ C₁ : ℝ, 0 < C₁ → ∀ᶠ n : ℕ in atTop, ∀ l ≤ r.g, ∀ j < r.J,
      Claims cal r u Λ C₁ d M k n l (Scales.lo r l j) (Scales.hi r l j) := by
  obtain ⟨ε,p⟩ := (Scales.small r).exists
  filter_upwards [prepare supply sl] with M m u tol narrow gam fine room C₁ cp
  filter_upwards [m.2 u tol narrow gam fine C₁ cp,
    Moments.all_lanes cal u tol sl fine m.1,Ordering.automatic p sl room cal k M,
    Moments.comparison cal u r ⟨fine,by linarith⟩] with n ready lane limit comp l hl j hj
  intro P Q hn hc hc' x y tx ty H J J' τ b q Z a v
  have hb : Scales.hi r l j ≤ r.p.nu := (Scales.first_upper r l j).trans
    (by linarith [r.p.hnu_pos])
  exact estimates (lane l hl (ready x) tx) (lane l hl (ready y) ty)
    comp hb (limit l hl j hj) a v

end
end CoulombR12.PinEstimates
