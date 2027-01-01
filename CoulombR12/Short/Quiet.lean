import CoulombR12.Short.Incident

/-! When the comparison retains only very large pulses, the true hit and the weaker comparison error suffice. No launch bound is used here. -/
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
variable {q : Sym2 V} {J : SimpleGraph V}
    (plan : Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)

structure Ordinary (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (U : Frame.Pulses b C n)
    (σ : V → Fin n) (p : V → RoughPin) (v y : V) (L R : ℝ) : Prop where
  ne : σ v ≠ σ y
  chord : (n:ℝ)^(-Monitor.α₀) ≤ Graph.values F.base u₀ (labels hn hc) s(σ v,σ y)
  accuracy : ∀ i ∈ b.inside s(v,y), ∀ t ∈ Icc 0 B.t₁,
    dist ((b.change (U.forces p)).run p i t) (history B t (σ i)) ≤ Route.coarse n / 4
  speed : ∀ i ∈ b.inside s(v,y), (b.change (U.forces p)).Bound p i L
  pins : ∀ i, b.free s(v,y) i → Frame.valid a T R (p i) ∧ Bridge C n (p i)

def Quiet (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (c d D : ℝ) (m : ℕ)
    (U : Frame.Pulses b C n) (v y : V) (L R : ℝ) (E : Set (V → RoughPin)) :=
  b.quiet U.H s(v,y) ∧
  ∀ p ∈ E, ∃ (B : GroupSystem n) (hn : 3 ≤ n) (hc : B.cls = fun _ => 0)
    (x : Free n) (σ : V → Fin n), Admitted F S r₁ u₀ c d D m hn hc x ∧
      Ordinary F u₀ hn hc U σ p v y L R

variable (f : b.B = Window.canonical F.toDensity)
    (ne : v ≠ y) (no : ¬ b.G.Adj v y) (k : chordCycleLen b.G s(v,y) ≤ 300)
    (quiet : Quiet F S r₁ u₀ c d D m U v y L R E)

namespace Uniform
include plan

lemma contact : Route.coarse n/4 + (error n + Route.coarse n/4) ≤ C * Route.coarse n := by
  have h := plan.pay.ordinary.large
  have cn := plan.cap
  have n₀ := zero_lt_one.trans_le h
  have u : 0 ≤ Route.coarse n := Real.rpow_nonneg n₀.le _
  have v : Jump.width C n ≤ C * Route.coarse n := by
    rw [Jump.width,Tree.radius_eq n₀]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h (by norm_num [Route.h₀])) (by linarith)
  linarith only [plan.width,v,le_mul_of_one_le_left u cn,u]

end Uniform

namespace Quiet
include quiet plan ne no

theorem physical :
    b.physical C n U.forces E v y R L (C * Route.coarse n) := by
  intro p hp
  obtain ⟨B,hn,hc,x,σ,f,g⟩ := quiet.2 p hp
  obtain ⟨_,_,_,h,t⟩ := f.stopped
  obtain ⟨l,r⟩ := b.ends ne no
  obtain ⟨s,k,z⟩ := of_values h (plan.controls h f.start f.delta t).contact g.ne g.chord
  have a₀ (i) (m : i ∈ b.inside s(v,y)) :
      dist ((b.change (U.forces p)).run p i s).1 (B.x (σ i) s) ≤ Route.coarse n/4 := by
    have a := g.accuracy i m s k
    rw [Prod.dist_eq] at a
    exact (le_max_left ..).trans a
  refine ⟨g.pins,g.speed,s,Icc_subset_Icc le_rfl h.first.mem.2 k,?_⟩
  rw [←dist_eq_norm]
  exact (dist_triangle _ (B.x (σ v) s) _).trans ((add_le_add (a₀ v l)
    ((dist_triangle _ (B.x (σ y) s) _).trans
      (add_le_add z (by rw [_root_.dist_comm]; exact a₀ y r)))).trans plan.contact)

end Quiet

end
end CoulombR12.Short
