import CoulombR12.Budget.Plain

/-! Choose once per graph. The upper envelope allows arbitrary measurable or nonmeasurable tie rules. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RetainedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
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
open Selection (accepted amount amount_nn number pool keep)
open Budget (Conditions Ready Base expect gain launch)

variable (opt : Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁)
    (pay : Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k m₁ M₀ J₁ obs)

def choices (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (ε : ℝ) (k : ℕ) (x : X₀) (T : Full n → Pins.Request n) :=
  ∀ H ∈ pool obs ε x, ∃ t : Ticket w (number obs x H) H,
    accepted obs ε k t x ∧ T H = t.request

def kept (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (d M ε : ℝ) (k b g : ℕ) (x : X₀) (T : Full n → Pins.Request n) :=
  ∑ H ∈ pool obs ε x, amount obs d M k b g H (T H) x

def retained (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (d M ε : ℝ) (k b g : ℕ) (y : State n) : ℝ≥0∞ :=
  ⨆ x : X₀, ⨆ (_ : x.val = y), ⨆ T, ⨆ (_ : choices obs ε k x T),
    ENNReal.ofReal (kept obs d M ε k b g x T)

theorem dominates {x : X₀} {T : Full n → Pins.Request n}
    (t : choices obs ε k x T) :
    ENNReal.ofReal (kept obs d M ε k b g x T) ≤ retained obs d M ε k b g x.val :=
  le_iSup_of_le x (le_iSup_of_le rfl (le_iSup_of_le T (le_iSup_of_le t le_rfl)))

include opt pay in
theorem lower (ts : Pruning.Tests w β k) (small : Pruning.SmallTrees w D Z k n)
    (s : g < 5*w.K) {x : X₀} (eq : equality obs g x) :
    ENNReal.ofReal (boundAt w n g / 2) ≤ retained obs d M ε k b g x.val := by
  obtain ⟨T,t,l⟩ := keep opt pay ts small s eq
  exact (ENNReal.ofReal_le_ofReal l).trans (dominates (T:=T) t)

theorem upper (y : State n) (W : Tickets w g n → ℝ≥0∞)
    (cover : ∀ t : Tickets w g n, ∀ x : X₀, x.val = y → accepted obs ε k t.2 x →
      ENNReal.ofReal (amount obs d M k b g t.1 t.2.request x) ≤ W t) :
    retained obs d M ε k b g y ≤ ∑ t, W t := by
  unfold retained
  refine iSup_le fun x => iSup_le fun e => iSup_le fun T => iSup_le fun t => ?_
  rw [Fintype.sum_sigma,kept,ENNReal.ofReal_sum_of_nonneg (fun _ _ => amount_nn)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (pool obs ε x)))
  refine Finset.sum_le_sum fun H h => ?_
  by_cases u : number obs x H = g
  · subst g
    obtain ⟨a,c,r⟩ := t H h
    rw [r]
    exact (cover ⟨H,a⟩ x e c).trans (Finset.single_le_sum (f:=fun a => W ⟨H,a⟩)
      (fun _ _ => bot_le) (Finset.mem_univ a))
  unfold number at u
  simp only [amount,Pins.retainedCost,Pins.outerWeight,plain29,u,↓reduceIte,
    zero_mul,mul_zero,ENNReal.ofReal_zero,zero_le]

end
end CoulombR12.RetainedDetails
