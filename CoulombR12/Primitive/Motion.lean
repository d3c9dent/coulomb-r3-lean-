import CoulombR12.Primitive.Level
import CoulombR3.Section3.RestoreDifference

/-! Identify the uncorrected remainder with the signed change in velocity minus the physical field primitive. -/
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

def onPath (F : FlowData a T) (B : GroupSystem n) (i : Fin n) (r : ℝ) :=
  F.base.E r (B.x i r)

include h in
lemma field_cont (i : Fin n) : ContinuousOn (onPath F B i) (Icc 0 B.t₁) :=
  F.base.hE_cont.comp (continuousOn_id.prodMk (Restoration.one_x h.orbit.physical i))
    (fun _ ht => ⟨⟨ht.1,ht.2.trans h.orbit.2.1⟩,trivial⟩)

include h in
lemma origin (i : Fin n) (ht : t ∈ Icc 0 B.t₁) :
    bulkRemainderIntegral F.base B i ∅ t =
      B.v i t - B.v i 0 - ∫ r in (0:ℝ)..t, onPath F B i r := by
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := h.orbit
  have arc := uIcc_subset_Icc (show (0:ℝ) ∈ Icc 0 B.t₁ from ⟨le_rfl,sys.1⟩) ht
  let E := Finset.univ.filter (fun j => j ≠ i)
  have j : IntervalIntegrable (fun r => ∑ j ∈ E, bulkPairForce B i j r) volume 0 t :=
    (intervalIntegrable_bulkPairForce_sum sys i E (by simp [E])).mono_set
      (by rw [uIcc_of_le sys.1]; exact arc)
  have w := ((field_cont h i).mono arc).intervalIntegrable (μ:=volume)
  rw [physical_v_sub_eq sys i ⟨le_rfl,sys.1⟩ ht,← intervalIntegral.integral_sub j w]
  apply intervalIntegral.integral_congr
  intro u _
  simp [bulkRemainderIntegrand,onPath,E]

end
end CoulombR12.Primitive
