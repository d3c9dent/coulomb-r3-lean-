import CoulombR12.Incidence.Sparse

/-! Choose comparison, launch and payment constants before the histories. The monitor uses a single representative class for all prescribed labels and graphs. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Short
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]

open Comparison
structure Uniform (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (A : Calibration F.base) (r₁ : Coordinates.Range) (u₀ : Graph.Settings)
    (c d D : ℝ) (m : ℕ) (C L R M K r₀ : ℝ) (n : ℕ) : Prop where
  cap : 1 ≤ C
  representations : Represents F (bulkKStar r₁.β) D m
  check : Check F S c d D C n
  controls : Controls A r₁ u₀ n
  width : 3*error n ≤ Jump.width C n
  pay : Frame.Ready F.toDensity a C L R M K r₀ (cell T F.C) (slope A) n
  free : Scale F.toDensity a L R M K r₀ ((1+a)*C) n

theorem uniform (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (A : Calibration F.base)
    (supply : A.Supply.{0} r₁.β) (cp : 0 < c) (dl : d ≤ Local.localTime F.M)
    (dn : 0 ≤ D) (rep : Represents F (bulkKStar r₁.β) D m)
    (cost : 1 ≤ C) (speed : F.M*T ≤ L) (rp : 0 < R) (mn : 0 ≤ M) (k : 1 ≤ K) (r₀ : ℝ) :
    ∀ᶠ n : ℕ in atTop, Uniform F S A r₁ u₀ c d D m C L R M K r₀ n := by
  have tp := F.ha.trans_le F.haT
  have lp : 0 < cell T F.C := (cell_spec F.base.hT F.base.hL0).1
  have cn : 0 ≤ (1+a)*C := mul_nonneg (by linarith [F.ha]) (zero_le_one.trans cost)
  have z := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [checks F S cp dn dl (zero_le_one.trans cost),
    Comparison.controls F r₁ u₀ supply,z.eventually (accuracy cost),
    z.eventually (Frame.ready F.toDensity tp F.ha.le speed rp mn k r₀ cost lp (slope_pos A)),
    z.eventually (Route.scales F.toDensity tp F.ha.le speed rp mn k r₀ cn)] with n t u w p q
  exact ⟨cost,rep,t,u,w,p,q⟩

end
end CoulombR12.Short
