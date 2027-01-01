import CoulombR12.ForceTree.Partner
import CoulombR3.Section3.CoarseShift

/-! The exact point-scale condition on present, physical measurements. It suffices that the two exponents together cost at most one tenth. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
open Exceptional hiding high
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
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays Primitive
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable {k : Fin n} (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (inj : Injective σ)
open PinMoment

def weight (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (i j : Fin n) :=
  Graph.values F.base u₀ (labels hn hc) s(i,j)

structure Point (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (i j : Fin n) (t d : ℝ) : Prop where
  ne : i ≠ j
  present : (n:ℝ)^(-Monitor.α₀) ≤ weight F u₀ hn hc i j
  scale : Pins.scaleAt (labels hn hc s(i,j)) t ≤
    Pins.scaleBudget (n:ℝ) d (weight F u₀ hn hc i j)
  date : -B.pulseInitialWindow i j a ≤ t
  last : t ≤ B.t₁

lemma budget (p : 1 ≤ N) (dp : d+Monitor.α₀/2 ≤ 1/10)
    (g : N^(-Monitor.α₀) ≤ r) :
    Pins.scaleBudget N d r ≤ TreeVolume.here N ^ 2 := by
  have np := zero_lt_one.trans_le p
  unfold Pins.scaleBudget TreeVolume.here
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos np _) g
      (show (-1/2:ℝ) ≤ 0 by norm_num)) (by positivity : 0 ≤ N^(-1/2+d))) ?_
  rw [←Real.rpow_mul np.le,←Real.rpow_add np,←Real.rpow_mul_natCast np.le]
  apply Real.rpow_le_rpow_of_exponent_le p
  push_cast; linarith

theorem Point.radius (q : Point F u₀ hn hc i j t d) (dp : d+Monitor.α₀/2 ≤ 1/10)
    (t₁ : 0 ≤ B.t₁) : B.r i j (pin t) ≤ TreeVolume.here n := by
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply TreeVolume.small_dist _ _ _ _ n₁
  have z := q.scale.trans (budget n₁ dp q.present)
  simp only [Pins.scaleAt] at z
  rw [min_eq_left (max_le q.last t₁)] at z
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,j) (by simpa using q.ne)) with b|b
  · rwa [b.1,b.2] at z
  rwa [b.1,b.2,B.r_symm j i,B.qScale_symm j i] at z

end
end CoulombR12.ForceTree
