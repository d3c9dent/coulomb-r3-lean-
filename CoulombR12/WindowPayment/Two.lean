import CoulombR12.WindowPayment.Central

/-! Fiberwise averaging on two distinct coordinates. The center of the second section depends on the first pin, which is left fixed until the last integration. -/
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

open IntervalDetails (factor constant integrated)
open Excisions (cap)

def joint (A : Graph.Settings) (p : LocalTestParams) (N : ℝ) (i j : I)
    (U : Set RoughPin) (x : I → RoughPin) :=
  if x i ∈ U then ENNReal.ofReal (factor A p N (x i).1 (x j).1) else 0

omit [Fintype I] in
lemma joint_meas (A : Graph.Settings) (p : LocalTestParams) (N : ℝ) (i j : I)
    {U : Set RoughPin} (h : MeasurableSet U) : Measurable (joint A p N i j U) := by
  refine Measurable.ite ((measurable_pi_apply i) h) (Measurable.ennreal_ofReal ?_) measurable_const
  unfold factor
  exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const measurable_const).add measurable_const

theorem integrate_two [∀ i, IsFiniteMeasure (ν i)] (A : Graph.Settings) (p : LocalTestParams)
    (N : ℝ) {i j : I} (ne : i ≠ j) {U : Set RoughPin} (h : MeasurableSet U)
    (dom : Excisions.Density (ν j) D₀ R) (rp : 0 < R) (m : ∀ k, ν k univ ≤ M₀) :
    ∫⁻ x, joint A p N i j U x ∂Measure.pi ν ≤
      (constant A N R D₀ M₀ * ENNReal.ofReal (span N p)) * (ν i U * cap I M₀) := by
  let g := fun x : I → RoughPin => if x i ∈ U then (1:ℝ≥0∞) else 0
  have mg : Measurable g := Measurable.ite ((measurable_pi_apply i) h)
    measurable_const measurable_const
  have a : {i} ⊆ Finset.univ \ {j} := by simp [ne]
  rw [lintegral_eq_lmarginal_univ (0 : I → RoughPin)]
  refine (Restriction.margin (Finset.singleton_subset_iff.mpr (Finset.mem_univ j))
    (joint_meas A p N i j h) mg ?_).trans (mul_le_mul_right ?_ _)
  · intro x _
    rw [lmarginal_singleton]
    simp only [joint,g,update_of_ne ne,update_self]
    by_cases u : x i ∈ U
    · simp only [u,ite_true,mul_one]
      exact integrated dom rp (m j) A p N _
    simp [u]
  refine (Restriction.const_margin a mg ?_).trans (mul_le_mul_right ?_ _)
  · intro x _
    rw [lmarginal_singleton]
    simp only [g,update_self]
    rw [←show U.indicator (fun _ => (1:ℝ≥0∞)) =
      (fun t => if t ∈ U then 1 else 0) from rfl,lintegral_indicator_const h,one_mul]
  refine (Finset.prod_le_prod (s:=(Finset.univ \ {j}) \ {i})
    (fun k _ => (m k).trans (le_max_left M₀ 1))).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ (le_max_right ..) (Finset.card_le_univ _)

end
end CoulombR12.WindowPayment
