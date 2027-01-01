import CoulombR12.ForceTree.Shear

/-! Restored measurements on short paths obey the bridge inequality and the small displacement test at the same time. -/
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
variable (q₀ : Point F u₀ hn hc i j t d) (dp : d+Monitor.α₀/2 ≤ 1/10)
    (start₀ : Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val)

structure Room (C L N : ℝ) : Prop where
  slip : L*price full N ≤ error N
  enough : error N+(1+C)*TreeVolume.here N ≤ Jump.width C N
  meet : 3*error N ≤ Jump.width C N

theorem room (cp : 1 ≤ C) (lp : 0 ≤ L) : ∀ᶠ n : ℕ in atTop, Room C L n := by
  have cn := zero_le_one.trans cp
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
  filter_upwards [Route.constants L lp (by norm_num [full] : -full.loss < -(0.1:ℝ)),
    Route.constants (1+C) (by positivity) (by norm_num : -(1/5:ℝ) < -(0.1:ℝ)),
    Comparison.accuracy cp,eventually_ge_atTop (1:ℝ)] with N u v w nn
  refine ⟨u,?_,w⟩
  have i : 0 ≤ error N := Real.rpow_nonneg (zero_le_one.trans nn) _
  change (1+C)*TreeVolume.here N ≤ error N at v
  linarith

include h q₀ dp start₀ in
theorem displaced (cp : 1 ≤ C) (bound : 2*F.base.C0 ≤ C)
    (z : Room C L n) (slip : D ≤ L*price full n)
    (date : f.1 = t) (r : ‖f.2-Restoration.segment B i j t‖ ≤ D) :
    ‖f.2.1‖ ≤ Jump.width C n ∧ Bridge C n f := by
  have g := r.trans (slip.trans z.slip)
  constructor
  · exact (norm_le_norm_sub_add _ (Restoration.segment B i j t).1).trans ((add_le_add
      ((norm_fst_le _).trans g) (segment h q₀ dp start₀ cp bound)).trans z.enough)
  intro neg
  rw [date] at neg
  have p := shear h q₀ dp start₀ cp bound
  rw [min_eq_left neg.le] at p
  refine ⟨‖B.vRel i j (pin t)‖,C*TreeVolume.here n,by rw [date]; exact p,le_rfl,?_⟩
  apply (norm_le_norm_sub_add f.2.2 (B.vRel i j (pin t))).trans
  rw [add_comm]
  refine add_le_add le_rfl (((norm_snd_le _).trans g).trans ?_)
  have m : 0 ≤ (n:ℝ)^(-(1/10:ℝ)) := by positivity
  exact (show error n = (n:ℝ)^(-(1/10:ℝ)) by norm_num [error]).trans_le
    (le_mul_of_one_le_left m cp)

end
end CoulombR12.ForceTree
