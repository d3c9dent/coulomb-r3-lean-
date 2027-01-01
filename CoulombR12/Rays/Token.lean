import CoulombR12.Rays.Unmarked
import CoulombR12.Hard.Physical

/-! The R12 measurement is the signed tree token. Undoing the shear recovers exactly the physical phase at the nonnegative date, with either orientation. -/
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
open PinMoment
variable {P₀ : Profile B e.left e.right} {C₇ : ℝ} {Z₁ : KeplerSolution}

def gauge (A : Calibration F.base) : Pins.Calibration :=
  ⟨A.tol,A.c,A.C,A.Cq,A.theta,1,A.ep,A.cp,A.Cp,A.cq,A.tp,le_rfl⟩

lemma displacement (e : LocalEdge B) (s : ℝ) :
    (Kick.token B e.left e.right s).2.1 = pinY e s := by
  have g : s - max s 0 = min s 0 := by
    rcases le_total s 0 with h|h
    · rw [max_eq_right h,min_eq_left h,sub_zero]
    rw [max_eq_left h,min_eq_right h,sub_self]
  rw [pinY,g]
  rfl

lemma unshear (e : LocalEdge B) (s : ℝ) :
    (pre (Kick.token B e.left e.right s)).2.1 =
      pinY e s + (max s 0 - s) • pinV e s := by
  rw [Kick.pre_token,pin_return]
  rfl

lemma pin_scale (e : LocalEdge B) (m : max t 0 ≤ B.t₁) :
    Kick.speed B.N (Kick.token B e.left e.right t) = e.hatQ t := by
  rw [Kick.token_speed,LocalEdge.hatQ,min_eq_right m]
  rfl

lemma phase (P₀ : Profile B e.left e.right) (h : max t 0 ∈ Icc 0 B.t₁) (k : B.t₁ ≤ T)
    (time : Z₁.T = T) (size : Z₁.N = B.N)
    (x : Z₁.z (max t 0) = pinY e t + (max t 0 - t) • pinV e t)
    (v : Z₁.v (max t 0) = pinV e t) :
    Kick.Launch B.N T (Kick.token B e.left e.right t) Z₁ := by
  refine ⟨⟨B.hN,h.2.trans k,?_⟩,time,size,x.trans (unshear e t).symm,v⟩
  rw [Kick.pre_token]
  exact norm_pos_iff.mp (P₀.hsep _ h)

end
end CoulombR12.Rays
