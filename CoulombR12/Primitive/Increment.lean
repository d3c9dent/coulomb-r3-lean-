import CoulombR12.Primitive.Motion
import CoulombR12.Primitive.Sum

/-! The signed increment bound on any subinterval in either time direction. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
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
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable (Y : RoughLeg (Icc (-a) T) F.base.E g)
  (acc : Accurate l F r₁ u₀ B) (sig : Signal l B a T C u₀ i g)

include h in
lemma span : Icc 0 B.t₁ ⊆ Icc (-a) T :=
  Icc_subset_Icc (neg_nonpos.mpr F.ha.le) h.orbit.2.1

include h acc sig in
lemma increment (hs : s ∈ Icc 0 B.t₁) (ht : t ∈ Icc 0 B.t₁) :
    ‖B.v i t - B.v i s - (∫ r in s..t, onPath F B i r)
      - ∫ r in s..t, g r‖ ≤ 2 * cost l r₁ n := by
  have b := (norm_sub_le ..).trans (add_le_add
    (from_start h acc sig ht) (from_start h acc sig hs))
  have it := field_cont h i
  rw [←intervalIntegral.integral_interval_sub_left
    (it.mono (uIcc_subset_Icc ⟨le_rfl,h.pos.le⟩ ht)).intervalIntegrable
    (it.mono (uIcc_subset_Icc ⟨le_rfl,h.pos.le⟩ hs)).intervalIntegrable,
    ←intervalIntegral.integral_interval_sub_left (sig.int.intervalIntegrable (a:=0))
      sig.int.intervalIntegrable,two_mul]
  rw [origin h i ht,origin h i hs] at b
  convert b using 2
  abel

def delta (B : GroupSystem n) (i : Fin n)
    (Y : RoughLeg (Icc (-a) T) F.base.E g) (r : ℝ) :=
  ‖B.x i r-Y.x r‖ + ‖B.v i r-Y.v r‖

def gap (F : FlowData a T) (B : GroupSystem n) (i : Fin n)
    (Y : RoughLeg (Icc (-a) T) F.base.E g) (r : ℝ) :=
  onPath F B i r - F.base.E r (Y.x r)

include h acc sig in
lemma residual (hs : s ∈ Icc 0 B.t₁) (ht : t ∈ Icc 0 B.t₁) :
    ‖(B.v i t-Y.v t) - (B.v i s-Y.v s) - ∫ r in s..t, gap F B i Y r‖ ≤
      2 * cost l r₁ n := by
  have b := Y.field_integrable _ (span h hs) _ (span h ht)
  have d := (field_cont h i).mono (uIcc_subset_Icc hs ht)
  have eq := Y.v_equation _ (span h hs) _ (span h ht)
  rw [intervalIntegral.integral_add b sig.int.intervalIntegrable] at eq
  unfold gap
  rw [intervalIntegral.integral_sub d.intervalIntegrable b]
  convert increment h acc sig hs ht using 2
  rw [sub_sub_sub_comm (B.v _ _),eq]
  abel

end
end CoulombR12.Primitive
