import CoulombR12.Primitive.Fees
import CoulombR12.Primitive.Speed

/-! The trajectory, velocity and root bounds on instantiated ATG comparison paths. Only the speed cap uses the initial support assumption. -/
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
open PinMoment
variable {Y₀ : ℝ} {k : ℕ} (eq : b.B = Window.canonical F.toDensity)
variable (w : Play l B F u₀ b σ p C D t) (acc : Accurate l F r₁ u₀ B)
    (tr : Tracks b p M R) (dn : 0 ≤ D)
variable {ε : ℝ} (start₀ : Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val)
    (fine₀ : Fine l F r₁ M K L n ε) (depth : R ≤ K*Real.log n)
    (slip : D ≤ L*price l n)

def cap (F : FlowData a T) (C : ℝ) := F.base.C0+1+F.C+C

structure Outcome (b : Frame V a T) (B : GroupSystem n) (σ : V → Fin n)
    (p : V → RoughPin) (ε H : ℝ) : Prop where
  whole : ∀ v, ∀ s ∈ Icc (-a) B.t₁, ‖(phase B (σ v) s).1-(b.run p v s).1‖ +
      ‖(phase B (σ v) s).2-(b.run p v s).2‖ ≤ ε
  dist : ∀ v, ∀ s ∈ Icc 0 B.t₁, Dist.dist (b.run p v s) (history B s (σ v)) ≤ ε/4
  bound : ∀ v, b.Bound p v H
  start : ∀ v, ‖b.initial p v‖ ≤ H

include h w acc tr dn start₀ fine₀ depth slip in
theorem accuracy (cp : 0 ≤ C) (ep : ε ≤ 1) : Outcome b B σ p ε (cap F C) := by
  have rn := (Nat.cast_nonneg _).trans (tr b.root).1
  have f := fine₀ R D rn depth dn slip
  have q := cost_nn (n:=n) l r₁
  have bn : 0 ≤ budget l F r₁ M R D n := by unfold budget; positivity
  have d : ∀ v, ∀ s ∈ Icc 0 B.t₁, Dist.dist (b.run p v s) (history B s (σ v)) ≤ ε/4 :=
    fun v _ hs => (comparison h w acc tr dn v hs).trans (by linarith)
  have m (v : V) : ‖b.initial p v‖ ≤ F.base.C0+1 := by
    have a := d v 0 ⟨le_rfl,h.pos.le⟩
    rw [b.origin,h.orbit.input,dist_eq_norm] at a
    have j : ‖x.val (σ v)‖ ≤ F.base.C0 := by
      rw [Prod.norm_def]
      exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans (start₀.state _)
    exact (norm_le_norm_sub_add ..).trans ((add_le_add a j).trans (by linarith))
  refine ⟨fun v _ hs => (whole h w acc tr dn v hs).trans (by linarith),d,?_,?_⟩
  · intro v s hs
    have z := speed (leg w.field p v) (w.signal v) h.setup.size cp hs
    change ‖(b.run p v s).2‖ ≤ ‖(b.run p v 0).2‖ + F.C + C at z
    rw [b.origin] at z
    exact z.trans (add_le_add_left (add_le_add_left ((norm_snd_le _).trans (m v)) _) _)
  intro v
  unfold cap
  exact (m v).trans (by linarith [F.pos])

end
end CoulombR12.Primitive
