import CoulombR12.WindowPayment.Scale
import CoulombR12.Excisions.Pins

/-! The ordinary unmarked pin costs the square of its speed cap, on the full product of pins and root. All remaining masses are explicit. -/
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

open Excisions (slow coeff cap)

def ordinary (I : Type) [Fintype I] (a T R C : ℝ) (D₀ M₀ K : ℝ≥0∞) :=
  cap I M₀ * (D₀ * coeff a T R * ENNReal.ofReal (C^2)) * K

theorem pin [∀ i, IsFiniteMeasure (ν i)] (i : I) (dom : Excisions.Density (ν i) D₀ R)
    (m : ∀ j, ν j univ ≤ M₀) (rp : 0 < R) (cp : 0 < C) (qp : 0 < Q) (a T : ℝ)
    {S : Set PhasePoint} (ms : MeasurableSet S)
    (h : ∀ t z, (t,z) ∈ E → t.1 i ∈ slow a T (C*Q) ∧ t.2 ∈ S) :
    AnchorVolume.Majorant ν E 0 (fun _ => 1)
      (ordinary I a T R C D₀ M₀ (volume S) * ENNReal.ofReal (Q^2) * power n 0) := by
  let U := slow a T (C*Q)
  have um : MeasurableSet U :=
    (measurable_fst measurableSet_Icc).inter ((measurable_snd.comp measurable_snd)
      measurableSet_closedBall)
  let V := (fun t : I → RoughPin => t i) ⁻¹' U
  have vm : MeasurableSet V := (measurable_pi_apply i) um
  refine ⟨(V ×ˢ S).indicator (fun _ => 1),measurable_const.indicator (vm.prod ms),?_,?_⟩
  · intro t z a v c
    rw [indicator_of_mem (show t ∈ V ×ˢ S from h t z a)]
    exact c z (by simp)
  rw [lintegral_indicator_const (vm.prod ms),one_mul,Measure.prod_prod,
    FirstEquality.power_zero,mul_one]
  have j : Measure.pi ν V ≤ cap I M₀ * (D₀ * coeff a T R * ENNReal.ofReal ((C*Q)^2)) := by
    rw [show V = (fun t : I → RoughPin => t i) ⁻¹' U from rfl,
      ←Measure.map_apply (measurable_pi_apply i) um,Measure.pi_map_eval,
      smul_apply,smul_eq_mul]
    exact mul_le_mul' (Excisions.others m i) (Excisions.low dom rp (by positivity) a T)
  refine (mul_le_mul_left j _).trans_eq ?_
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg C)]
  unfold ordinary
  ring

end
end CoulombR12.WindowPayment
