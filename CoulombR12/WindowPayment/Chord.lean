import CoulombR12.WindowPayment.Ordinary

/-! Subcase 2b with the common compact restriction from the measured chord estimate. No speed-dependent constant is taken outside the bin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WindowPayment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles Reduction
open TreeVolume (Ed label)
open FirstEquality (power power_plus power_le)
open Seeds (Compatible internal graphOf)
open VelocityTest (name keptSet)
open Flight (adjusted)
open IntervalEvent (Hit Duo)
open IntervalTail (Costs span)
open IntervalDetails (charge)
open IntervalDecision (Heavy)
open CoulombR12.Tree (μ₁)
open CoulombR3.Section4.Marginal (Free)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {n k : ℕ} {a σ D Z d M C ε N β χ ρ δ τ v Q G q R : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {H : Full n} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {F : FlowData a σ}
    {cal : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {η : ℝ} {I₀ : Full n} {a₀ : Specification.Route w H}
    {l : Ed a₀.q} {s₁ s₂ : ℝ} {e f : LocalEdge P} {p : LocalTestParams}
    (tr : Monitor.Stopped F w A D Z Λ z₀ hn hc x₀)
    (reg : Dates.Ready cal A w.p Λ d M P)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p P.N)
    (left : label a₀.q l = name e) (ml : l ∈ internal a₀)
    (off : ¬Marks.marked F.base A.ψ e)
    (plain : ¬Marks.marked F.base A.ψ f)
    (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (pair : Duo F w A β η k hn hc e f I₀ (graphOf a₀))
    (co : Compatible w F.base A β k hn hc a₀)

open TreeVolume (Config)
open Volume (paired tagged laws)
open OneChord (spine onTree)
open Excisions (slow)
variable {K J : ℝ≥0∞}

open Returns (Weights Threshold)
open Spread (loose)
open MeasuredChord (Located)
open CoulombR12.Tree (μ₀)
attribute [local irreducible] Density.move

def slowFee (w : Coordinates.Range) (p : LocalTestParams) :=
  10*p.chi + p.lamStar + TwoWeights.loss w

def slowPower (w : Coordinates.Range) (p : LocalTestParams) :=
  -1+14*p.chi + p.lamStar + TwoWeights.loss w + 60*w.p.nu - Fan.η/1000

theorem chord_payment (p : LocalTestParams) (F : FlowData a σ) (w : Coordinates.Range)
    (cal : Calibration F.base) (A : Graph.Settings) (J₀ : ℕ) (Z M₁ : ℝ)
    (bar : A.Tbar = a) (zn : 0 ≤ Z) (mp : 0 ≤ M₁)
    (fine : A.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ {X : Set (State n)} {d M ε v η D c d₁ D₁ β : ℝ} {k b m : ℕ}
      {Λ : Finset ℝ} {J₁ : Set PhasePoint} {W : Weights}
      {S : Threshold W (Initial.law F.extended)}
      {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X},
      ChordSection.Info obs cal d M ε v η μ₁ k b J₀ J₁ →
      ∀ {H : Full n} {a₀ : Specification.Route w H},
      (graphOf a₀).edgeSet.ncard ≤ J₀ →
      ∀ (h : Anchor.Mount a₀), (∀ i ∈ internal a₀, ¬tagged a₀.F a₀.q i ∧ ¬paired a₀.q i) →
      ∀ x y, loose a₀ (x,y) → ∀ L : Volume.Shell a₀.q,
      ∀ (Q₀ : ℝ), 0 < Q₀ → ∀ (clock : (spine a₀ → RoughPin) → ℝ)
        (E : Set (Config (spine a₀) × PhasePoint)), IsCompact E →
        (∀ t z, (t,z) ∈ E → Located obs cal d M ε v η k b J₁ h x y L M₁ Q₀ clock t z) →
        Paid A p n Q₀ (slowFee w p) (onTree a₀ (laws w cal A v L a₀.F)) E
          (K * ENNReal.ofReal (Real.log n ^ 3) * ENNReal.ofReal 4 * logCost n A *
            power n (slowPower w p)) := by
  obtain ⟨K,k,q⟩ := MeasuredChord.payment F w cal A J₀ Z M₁ bar zn mp fine wide
  refine ⟨K,k,?_⟩
  filter_upwards [q,eventually_ge_atTop (3:ℕ)] with n f nn
    X d M ε v η D c d₁ D₁ β k b m Λ J₁ W S obs info H a₀ size h plain x y chord L Q₀ qp clock E compact live
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine (scale A p (slowFee w p) (zero_lt_one.trans_le one) qp
    (f info size h plain x y chord L Q₀ qp clock E compact live)).mono ?_
  refine mul_le_mul_right (power_le one ?_) _
  unfold slowFee slowPower
  linarith only [w.p.hnu_pos]

end
end CoulombR12.WindowPayment
