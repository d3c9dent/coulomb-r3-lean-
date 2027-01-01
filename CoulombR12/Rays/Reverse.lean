import CoulombR12.Rays.Impulse
import CoulombR12.Rays.Band

/-! Either orientation of the measured relative phase gives the required impulse and speed. Reversing the edge reverses the force and preserves the signed time. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rays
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
variable {C₇ : ℝ} {Z₁ : KeplerSolution}

theorem Impulse.flip (r : Impulse B a T C i j f) : Impulse B a T C j i (Kick.flip f) := by
  refine ⟨Kick.flip_admitted r.valid,?_⟩
  have d (t) : bulkPairForce B j i t = -bulkPairForce B i j t := by
    rw [bulkPairForce,bulkPairForce,←neg_sub,Kick.negK,smul_neg]
  simp only [d,Kick.flip_force,Pi.neg_apply,neg_sub_neg,norm_sub_rev (Kick.force _ _ _ _)]
  exact r.close

theorem orient (r : Impulse B a T C e.left e.right (Kick.token B e.left e.right t))
    (eq : s(e.left,e.right) = s(i,j)) :
    Impulse B a T C i j (Kick.token B i j t) := by
  rcases Sym2.eq_iff.mp eq with z|z
  · rw [z.1,z.2] at r; exact r
  have y := r.flip
  rw [Kick.flip_token,z.1,z.2] at y
  exact y

theorem oriented_speed (eq : s(e.left,e.right) = s(i,j)) (m : max t 0 ≤ B.t₁) :
    Kick.speed B.N (Kick.token B i j t) = e.hatQ t := by
  rw [←pin_scale e m]
  rcases Sym2.eq_iff.mp eq with z|z
  · rw [z.1,z.2]
  rw [z.1,z.2,←Kick.flip_token,Kick.flip_speed]

end
end CoulombR12.Rays
