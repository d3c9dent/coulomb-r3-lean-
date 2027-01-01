import CoulombR12.RetainedDetails.Majorant

/-! The two displayed rank estimates with the same observation and the same retained sum. -/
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

variable (u : Base F w cal₀ A Λ d ε D Z β v k)
    (par : Integrals.Parameters F S₀ w A c₀ d₁ D₁ m₁ M₀ G₀)
    (pre : Ready F w cal₀ A Λ d ε D Z v k b)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J n)) (r₀ : Ranks.Enough r)

include u par pre safe r₀ in
theorem by_rank (h : Conditions w v r M₀) :
    ∀ᶠ M : ℝ in atTop, ∀ g : ℕ, g < 5*w.K →
      ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ n : ℕ in atTop, ∀ {X₀ : Set (State n)}
        (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀),
        (∀ y ∈ X₀, launch F S₀ G₀ J n y) →
        (∃ W : State n → ℝ≥0∞, Measurable W ∧
          (∀ᵐ y ∂Volume.iid F.base (Fin n), retained obs d M ε k b g y ≤ W y) ∧
          (∫⁻y, W y ∂Volume.iid F.base (Fin n)) ≤ ENNReal.ofReal (U*(n:ℝ)^
            (if g = 0 then 1+w.δ/2 else if g < Ranks.limit r M₀ then 1-d₀/2 else -35))) ∧
        (∀ x : X₀, equality obs g x →
          ENNReal.ofReal (boundAt w n g / 2) ≤ retained obs d M ε k b g x.val) ∧
        Volume.iid F.base (Fin n) (Subtype.val '' {x | equality obs g x}) ≤
          ENNReal.ofReal (V*(n:ℝ)^
            (if g = 0 then -w.δ/2 else if g < Ranks.limit r M₀ then -d₀/4 else (-34:ℝ))) := by
  filter_upwards [eventually_ge_atTop 1,Budget.survey u par J] with M m t g s
  obtain ⟨C,p⟩ := (Budget.options u par pre safe r₀ m).exists
  obtain ⟨U,up,q⟩ := h.bound s F A Z C k b
  obtain ⟨V,vp,o⟩ := h.rank s F A Z C k b
  have e : -Budget.gain w r M₀ g =
      (if g = 0 then -w.δ/2 else if g < Ranks.limit r M₀ then -d₀/4 else (-34:ℝ)) := by
    unfold Budget.gain
    split_ifs <;> simp only [neg_div]
  refine ⟨U,V,up,vp,?_⟩
  filter_upwards [t,p 1 zero_le_one 1 le_rfl,u.trees,q,o] with n m₀ opt sm h₁ h₂ X₀ obs E
  have pay := m₀ obs E
  obtain ⟨W,a,b₁,c⟩ := majorant opt pay u.du g
  rw [e] at h₂
  exact ⟨⟨W,a,b₁,c.trans h₁⟩,fun _ => lower opt pay u.tests sm s,
    (probability opt pay u.tests sm u.du s).trans h₂⟩

end
end CoulombR12.RetainedDetails
