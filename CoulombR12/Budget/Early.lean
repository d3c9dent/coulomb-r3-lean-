import CoulombR12.Budget.Plain

/-! The counting and tree thresholds precede the choice of the pin constant. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Budget
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages
open Coordinates.Range (Branch)
open TreeVolume (Ed bridges)
open FirstEquality (Ticket Tickets coefficient power power_le power_plus power_times
  power_zero power_one power_nn boundAt entryFee encode size_tree)
open CoulombR12.Tree (d₀)
open Ranks (saved)
open Selection (due count levels baseCost)
variable {n k b r i j g m M₀ : ℕ} {a σ D Z d M K ε N β v C Y x y : ℝ}
    {B : VlasovBackground} {w : Coordinates.Range} {A : Graph.Settings} {H : Full n}
    {F : FlowData a σ} {q : Branch H}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size

open Returns (Threshold Weights)
open Passages.Angles (Calibration)
open CoulombR12.Comparison (monitor)
open Selection (equality Survey)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)} {cal₀ : Calibration F.base}
    {c₀ d₁ D₁ C₀ L₀ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint} {Λ : Finset ℝ}
    {X₀ : Set (State n)} {E : ∀ n, State n → Prop}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {G₀ : ∀ n, Set (State n)} {J : ℕ → Set PhasePoint}

structure Early (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (Λ : Finset ℝ) (d ε β : ℝ) (k : ℕ) : Prop where
  tiny : Scales.Tiny w ε
  delta : w.δ' ≤ w.p.deltaStar
  supply : cal₀.Supply.{0} w.β
  slots : Dates.Slots w Λ d
  dp : d+Monitor.α₀/2 ≤ 1/10
  small : w.β ≤ Fan.β₀/4000
  tests : Pruning.Tests w β k
  gamma : w.γ < Scales.maximum w
  gaps : FirstEquality.Gaps w
  one : ε < 1

structure Late (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (v : ℝ) : Prop where
  reg : ExteriorBounds.Regime w cal₀ A
  len : a = A.Tbar
  mark : Initial.fineMark A.ψ
  lo : Scales.maximum w ≤ v
  hi : v ≤ 1/18
  tight : Measured.Tight F.base A v
  room : Plain.Room w A

theorem early (u : Early F w cal₀ Λ d ε β k) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → D < selectionCut29 ε →
    5+4/D^2 ≤ w.C → ∀ b : ℕ, ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ (A : Graph.Settings) (v : ℝ), Late F w cal₀ A v → A.A ≤ a₀ →
      Base F w cal₀ A Λ d ε D Z β v k ∧ Ready F w cal₀ A Λ d ε D Z v k b := by
  have es : ε < w.α/10 := by
    linarith [u.tiny.2.2,min_le_left w.α w.σ,w.ha]
  filter_upwards [Restriction.prepared F cal₀ u.tiny u.delta u.gamma u.supply,
    Graph.terminal w, Pruning.small_trees w k,
    Extraction.select w u.gaps k u.tiny.1 es u.slots.sizes.1,
    Extraction.levels w u.tiny.1 u.one k] with Z p t r s l D dp du cut c b
  obtain ⟨a₀,ap,h⟩ := p D dp du k b
  refine ⟨a₀,ap,?_⟩
  intro A v o sm
  refine ⟨⟨u.tiny,o.reg,u.delta,u.supply,o.len,o.mark,u.slots,du,o.lo,o.hi,o.tight,o.room,
    u.dp,u.small,u.tests,t D dp du c,r D dp,s D dp cut,l D dp⟩,?_⟩
  intro M m
  filter_upwards [h A o.reg sm o.len u.slots m] with C q C₀ z L₀ e
  exact q C₀ z v o.lo o.hi o.tight L₀ e

end
end CoulombR12.Budget
