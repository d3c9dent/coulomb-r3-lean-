import CoulombR12.Budget.Charge
import CoulombR12.Anchors.Threshold
import CoulombR12.Restriction.Prepared

/-! The common launch set and the two time-selection conclusions at every stop. -/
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

def launch (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended))
    (G₀ : ∀ n, Set (State n)) (J : ℕ → Set PhasePoint) (n : ℕ) (y : State n) :=
  y ∈ G₀ n ∧ (∀ i, y i ∈ Initial.inner F S₀ n) ∧ ∀ i, y i ∈ J n

theorem high_launch (par : Integrals.Parameters F S₀ w A c₀ d₁ D₁ m₁ M₀ G₀)
    (h : High F.extended (fun n y => ∀ i, y i ∈ J n)) :
    High F.extended (launch F S₀ G₀ J) := par.prob.both ((Initial.all_inner F S₀).both h)

structure Base (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d ε D Z β v : ℝ) (k : ℕ) : Prop where
  tiny : Scales.Tiny w ε
  reg : ExteriorBounds.Regime w cal₀ A
  delta : w.δ' ≤ w.p.deltaStar
  supply : cal₀.Supply.{0} w.β
  len : a = A.Tbar
  mark : Initial.fineMark A.ψ
  slots : Dates.Slots w Λ d
  du : D ≤ 1
  lo : Scales.maximum w ≤ v
  hi : v ≤ 1/18
  tight : Measured.Tight F.base A v
  room : Plain.Room w A
  dp : d+Monitor.α₀/2 ≤ 1/10
  small : w.β ≤ Fan.β₀/4000
  tests : Pruning.Tests w β k
  term : ∀ᶠ n in atTop, Graph.Terminal w D Z n
  trees : ∀ᶠ n in atTop, Pruning.SmallTrees w D Z k n
  select : ∀ᶠ n in atTop, Extraction.Selects w ε d D Z k n
  levels : ∀ᶠ n in atTop, Extraction.Levels w ε D Z k n

variable (u : Base F w cal₀ A Λ d ε D Z β v k)
    (par : Integrals.Parameters F S₀ w A c₀ d₁ D₁ m₁ M₀ G₀)
include u par in
theorem survey (J : ℕ → Set PhasePoint) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ {X₀ : Set (State n)}
      (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀),
      (∀ y ∈ X₀, launch F S₀ G₀ J n y) →
      Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k m₁ M₀ (J n) obs := by
  have l := u.reg
  have sl := u.slots
  obtain ⟨_,_,_,_,t⟩ := Dates.stopped F A u.len l.bar w u.delta u.supply l.tol
    l.narrow l.fine l.gamma sl.support sl.member sl.sizes.1 sl.less D Z
  filter_upwards [t] with M t
  filter_upwards [t,u.term,u.select,u.levels,Dates.changes cal₀ A w.p
    (by linarith [l.fine,A.pp]) sl.less.le] with n q term h lev c X₀ obs good
  refine ⟨?_,fun x => (good _ x.2).2.1,fun x => (good _ x.2).2.2,
    fun x => par.fan n _ (good _ x.2).1⟩
  intro x
  obtain ⟨_,s,a⟩ := q term (obs.first x) (obs.good x).start
  exact ⟨s,Dates.both s (by rw [s.size];exact c) sl a h lev⟩

end
end CoulombR12.Budget
