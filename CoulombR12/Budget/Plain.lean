import CoulombR12.Budget.Setup

/-! Proposition p:plain with all the integral and selection inputs derived from the common scales. -/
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

def Ready (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d ε D Z v : ℝ) (k b : ℕ) :=
  ∀ M : ℝ, 1 ≤ M → ∀ᶠ C : ℝ in atTop, ∀ C₀ : ℝ, 0 ≤ C₀ →
    ∀ L₀ : ℝ, 1 ≤ L₀ → ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n →
      ∀ J : Set PhasePoint, Measured.safe F n J →
      Restriction.Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J

variable (u : Base F w cal₀ A Λ d ε D Z β v k)
    (par : Integrals.Parameters F S₀ w A c₀ d₁ D₁ m₁ M₀ G₀)
    (pre : Ready F w cal₀ A Λ d ε D Z v k b)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J n)) (r₀ : Ranks.Enough r)

include u par pre safe r₀ in
theorem options (hm : 1 ≤ M) :
    ∀ᶠ C : ℝ in atTop, ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ L₀ : ℝ, 1 ≤ L₀ → ∀ᶠ n in atTop,
      Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n (J n) := by
  have z := u.reg.tol.ge
  have mp : 0 ≤ M := by linarith
  filter_upwards [pre M hm,Unmarked.thresholds par u.supply u.len u.mark z u.slots.support mp,
    Anchors.thresholds par u.supply u.len u.mark z u.slots.support mp] with C p q t C₀ j L₀ l
  filter_upwards [p C₀ j L₀ l,q.2,t.2,safe,u.term,Anchors.costs F cal₀ A u.tight.inflation]
    with n h a b sj term y
  have w₁ := h term _ sj
  have r := w₁.ready.regular.data
  exact ⟨w₁,by exact_mod_cast r.large,l,u.room,u.dp,q.1,a,b,u.small,y,r₀,r.bounds⟩

include u par pre safe r₀ in
theorem proposition_plain (h : Conditions w v r M₀) :
    Monitor.Charge F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁) β
      (launch F S₀ G₀ J) Monitor.Observation.equal := by
  obtain ⟨M,m,t⟩ := ((eventually_ge_atTop 1).and (survey u par J)).exists
  obtain ⟨C,p⟩ := (options u par pre safe r₀ m).exists
  exact charge h u.tests u.du u.trees (p 1 zero_le_one 1 le_rfl) t

end
end CoulombR12.Budget
