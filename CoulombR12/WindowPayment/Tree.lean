import CoulombR12.WindowPayment.Two

/-! The full root and tree law bound including both pins, all other masses, and the original tree exponent. J accounts for central normalization when required. -/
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
variable {I : Type} [Fintype I] {ν : I → Measure RoughPin}
    {E : Set (Config I × PhasePoint)} {K J C₀ D₀ M₀ : ℝ≥0∞} {y gain b : ℝ}

open IntervalDetails (constant)
open Excisions (cap coeff slow)

def budget (N : ℕ) (p : LocalTestParams) (Q : ℝ) (J : ℝ≥0∞) :=
  J * ENNReal.ofReal (4/Q^2) * power N (-1+4*p.chi) * power N (10*p.chi)

def integrand (A : Graph.Settings) (p : LocalTestParams) (n : ℕ) (Q : ℝ) (J : ℝ≥0∞)
    (i j : I) (U : Set RoughPin) (S : Set PhasePoint) (x : Config I) :=
  budget n p Q J * (joint A p n i j U x.1 * S.indicator (fun _ => 1) x.2)

omit [Fintype I] in
lemma measurable (A : Graph.Settings) (p : LocalTestParams) (n : ℕ) (Q : ℝ) (J : ℝ≥0∞)
    (i j : I) {U : Set RoughPin} {S : Set PhasePoint} (m : MeasurableSet U)
    (s : MeasurableSet S) : Measurable (integrand A p n Q J i j U S) :=
  measurable_const.mul (((joint_meas A p n i j m).comp measurable_fst).mul
    ((measurable_const.indicator s).comp measurable_snd))

theorem tree_payment [∀ i, IsFiniteMeasure (ν i)] (A : Graph.Settings) (p : LocalTestParams)
    (np : 0 < (n:ℝ)) {i j : I} (ne : i ≠ j)
    (dom : Excisions.Density (ν j) D₀ R) (rp : 0 < R) (m : ∀ k, ν k univ ≤ M₀)
    {U : Set RoughPin} (h : MeasurableSet U) {S : Set PhasePoint} (s : MeasurableSet S)
    (qp : 0 < Q) (main : ν i U ≤ K * ENNReal.ofReal (Q^2)) (J : ℝ≥0∞) :
    ∫⁻ x, integrand A p n Q J i j U S x ∂(Measure.pi ν).prod volume ≤
      J * ENNReal.ofReal 4 * constant A n R D₀ M₀ * K * cap I M₀ * volume S *
        power n (-1+14*p.chi-p.nu) := by
  have a := joint_meas A p n i j h
  have b : Measurable (S.indicator fun _ => (1:ℝ≥0∞)) := measurable_const.indicator s
  have u : Measurable (fun x : Config I => joint A p n i j U x.1 * S.indicator (fun _ => (1:ℝ≥0∞)) x.2) :=
    (a.comp measurable_fst).mul (b.comp measurable_snd)
  unfold integrand
  rw [lintegral_const_mul _ u,
    lintegral_prod_mul a.aemeasurable b.aemeasurable,lintegral_indicator_const s,one_mul]
  have g := (integrate_two A p n ne h dom rp m).trans
    (mul_le_mul_right (mul_le_mul_left main _) _)
  refine (mul_le_mul_right (mul_le_mul_left g _) _).trans_eq ?_
  have r : ENNReal.ofReal (4/Q^2)*ENNReal.ofReal (Q^2) = ENNReal.ofReal 4 := by
    rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ 4/Q^2),div_mul_cancel₀ _ (by positivity)]
  rw [show -1+14*p.chi-p.nu = (-1+4*p.chi)+10*p.chi + -p.nu by ring,
    power_plus np,power_plus np,←r]
  unfold budget
  rw [show ENNReal.ofReal (span n p) = power n (-p.nu) from rfl]
  ring

end
end CoulombR12.WindowPayment
