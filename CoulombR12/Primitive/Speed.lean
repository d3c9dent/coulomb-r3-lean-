import CoulombR12.Primitive.Leg

/-! The single-pin mass estimate yields a speed cap on the entire signed interval. -/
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

lemma strength (sig : Signal l B a T C u₀ i g) (size : B.N = n) (p : 0 ≤ C) :
    (∫ s in Icc (-a) T, ‖g s‖) ≤ C := by
  rcases sig with ⟨rfl,_⟩|⟨j,z,h,d,res,rfl,_⟩
  · simpa using p
  have a₁ := res.valid.2.2.1
  have v : Kick.mass B.N a T z ≤ C :=
    (le_trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))) a₁).trans
      (mul_le_of_le_one_right p (Kick.speed_le _ _))
  rw [size] at v
  exact v

include sig in
theorem speed (size : B.N = n) (p : 0 ≤ C) (hs : s ∈ Icc (-a) T) :
    ‖Y.v s‖ ≤ ‖Y.v 0‖ + F.C + C := by
  have y := center F
  have b := Y.field_integrable _ y _ hs
  have z := Y.v_equation _ y _ hs
  rw [intervalIntegral.integral_add b sig.int.intervalIntegrable] at z
  have c : ‖∫ t in (0:ℝ)..s, F.base.E t (Y.x t)‖ ≤ F.C := by
    have h : |s-0| ≤ 1 := by
      rw [sub_zero,abs_le]; constructor <;> linarith [hs.1,hs.2,F.haT,F.hT]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ =>
      F.base.hE_bound_global r (Y.x r))).trans (mul_le_of_le_one_right F.pos h)
  have d : ‖∫ t in (0:ℝ)..s, g t‖ ≤ C :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      ((setIntegral_mono_set sig.int.norm.integrableOn (Eventually.of_forall (fun _ => norm_nonneg _))
        (Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc y hs)))).trans
          (strength sig size p))
  have k := norm_le_norm_sub_add (Y.v s) (Y.v 0)
  rw [z] at k
  exact k.trans ((add_le_add ((norm_add_le ..).trans (add_le_add c d)) le_rfl).trans_eq (by ring))

end
end CoulombR12.Primitive
