import CoulombR12.RetainedDetails.Kept

/-! A joint measurable upper bound on the original sample space, followed by Markov on the same bound. -/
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

include opt pay in
theorem majorant (du : D ≤ 1) (g : ℕ) :
    ∃ W : State n → ℝ≥0∞, Measurable W ∧
      (∀ᵐ y ∂Volume.iid F.base (Fin n), retained obs d M ε k b g y ≤ W y) ∧
      (∫⁻y, W y ∂Volume.iid F.base (Fin n)) ≤ Budget.sum F w A Z v C k b r M₀ g n := by
  choose f m l e using (fun t : Tickets w g n => Selection.total opt pay du t)
  refine ⟨fun y => ∑ t, f t y,Finset.measurable_sum _ (fun _ _ => m _),?_,?_⟩
  · filter_upwards [ae_all_iff.mpr e] with y hy
    exact upper y (fun t => f t y) hy
  rw [lintegral_finsetSum _ (fun _ _ => m _)]
  exact Finset.sum_le_sum fun _ _ => l _

include opt pay in
theorem expectation (du : D ≤ 1) (g : ℕ) :
    (∫⁻y, retained obs d M ε k b g y ∂Volume.iid F.base (Fin n)) ≤
       Budget.sum F w A Z v C k b r M₀ g n := by
  obtain ⟨W,_,dom,val⟩ := majorant opt pay du g
  exact (lintegral_mono_ae dom).trans val

include opt pay in
theorem probability (ts : Pruning.Tests w β k) (small : Pruning.SmallTrees w D Z k n)
    (du : D ≤ 1) (s : g < 5*w.K) :
    Volume.iid F.base (Fin n) (Subtype.val '' {x | equality obs g x}) ≤
      Budget.rankCost F w A Z v C k b r M₀ g n := by
  obtain ⟨W,m,dom,val⟩ := majorant opt pay du g
  have n₃ : 0 < (n:ℝ) := by linarith [opt.n₃]
  have p : 0 < boundAt w n g/2 := by unfold boundAt; positivity
  refine le_trans (measure_mono_ae ?_) ((meas_ge_le_lintegral_div m.aemeasurable
    (ENNReal.ofReal_pos.mpr p).ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right val _))
  filter_upwards [dom] with y hy
  rintro ⟨z,eq,rfl⟩
  exact (lower opt pay ts small s eq).trans hy

end
end CoulombR12.RetainedDetails
