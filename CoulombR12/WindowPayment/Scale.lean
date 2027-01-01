import CoulombR12.WindowPayment.Unit

/-! A common measurable majorant for all histories over the same input configuration. Uniformity in the original bin is retained. -/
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

def Paid (A : Graph.Settings) (p : LocalTestParams) (n : ℕ) (Q y : ℝ)
    (ν : I → Measure RoughPin) (E : Set (Config I × PhasePoint)) (J : ℝ≥0∞) :=
  ∃ g : Config I → ℝ≥0∞, Measurable g ∧
    (∀ u z, (u,z) ∈ E → ∀ q m : ℝ, Q/2 ≤ q → (n:ℝ)^(1-4*p.chi)*q^2 ≤ m →
      tariff A m n y ≤ g u) ∧
    (∫⁻ u, g u ∂(Measure.pi ν).prod volume) ≤ J

lemma Paid.mono (a : Paid A p n Q y ν E J) (h : J ≤ K) : Paid A p n Q y ν E K := by
  obtain ⟨g,m,f,r⟩ := a
  exact ⟨g,m,f,r.trans h⟩

theorem scale (A : Graph.Settings) (p : LocalTestParams) (y : ℝ)
    (np : 0 < (n:ℝ)) (qp : 0 < Q)
    (u : AnchorVolume.Majorant ν E b (fun _ => 1)
      (K * ENNReal.ofReal (Q^2) * power n gain)) :
    Paid A p n Q y ν E
      (K * ENNReal.ofReal 4 * logCost n A * power n (-1+4*p.chi+y+gain)) := by
  obtain ⟨f,m,h,g⟩ := u
  refine ⟨fun t => fee A n p Q y * f t,measurable_const.mul m,?_,?_⟩
  · intro t z a q r lo large
    exact (fee_bound A np qp lo large y).trans
      (le_mul_of_one_le_right bot_le (h t z a 1 (fun _ _ => le_rfl)))
  rw [lintegral_const_mul _ m]
  exact (mul_le_mul_right g _).trans_eq (cancellation A np qp K y gain)

omit [Fintype I] in
include tr reg co hit left ml off plain ep caps pair in
theorem realized (g : Config I → ℝ≥0∞) {u : Config I} {z : PhasePoint}
    (a : (u,z) ∈ E) (low : Q/2 ≤ e.initialScale)
    (h : ∀ t z, (t,z) ∈ E → ∀ q m : ℝ, Q/2 ≤ q → (n:ℝ)^(1-4*p.chi)*q^2 ≤ m →
      tariff A m n (10*p.chi + p.lamStar + TwoWeights.loss w) ≤ g t) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc * debit p e f ≤ g u :=
  (cyclic tr reg hit left ml off plain ep caps pair co).trans (h u z a _ _ low hit.high)

end
end CoulombR12.WindowPayment
