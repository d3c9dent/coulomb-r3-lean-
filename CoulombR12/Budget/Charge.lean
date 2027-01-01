import CoulombR12.Budget.Decay

/-! The outer probability of first equality under simultaneous observation. -/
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

theorem union (opt : Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁)
    (pay : Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k m₁ M₀ J₁ obs)
    (ts : Pruning.Tests w β k) (small : Pruning.SmallTrees w D Z k n) (du : D ≤ 1) :
    Volume.iid F.base (Fin n) (Subtype.val '' {x | obs.equal x}) ≤
      allRanks F w A Z v C k b r M₀ n := by
  let G := fun g => Subtype.val '' {x | equality obs g x}
  have t : Subtype.val '' {x | obs.equal x} ⊆ ⋃ g ∈ Finset.range (5*w.K), G g := by
    rintro _ ⟨x,⟨g,s,h⟩,rfl⟩
    exact mem_iUnion₂.mpr ⟨g,s,x,h,rfl⟩
  exact (measure_mono t).trans ((measure_biUnion_finset_le _ G).trans
    (Finset.sum_le_sum fun _ m => Selection.markov opt pay ts small du (Finset.mem_range.mp m)))

theorem charge (par : Conditions w v r M₀) (ts : Pruning.Tests w β k) (du : D ≤ 1)
    (small : ∀ᶠ n in atTop, Pruning.SmallTrees w D Z k n)
    (opt : ∀ᶠ n in atTop, Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n (J n))
    (pay : ∀ᶠ n in atTop, ∀ {X₀ : Set (State n)}
      (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀),
      (∀ y ∈ X₀, E n y) → Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k m₁ M₀ (J n) obs) :
    Monitor.Charge F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁) β E Monitor.Observation.equal := by
  refine ⟨_,par.decay F A Z C k b,?_⟩
  filter_upwards [small,opt,pay] with n s h p X₀ obs g
  exact union h (p obs g) ts s du

end
end CoulombR12.Budget
