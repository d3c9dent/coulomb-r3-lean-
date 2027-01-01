import CoulombR12.Rays.Token

/-! The hard threshold forces the impact distance and the inverse reference speed into the ranges used in the signed pin tests. The constant is fixed for all histories. -/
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

def Radius (F : FlowData a T) (A : Calibration F.base) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) (n : ℕ) :=
  ∀ {B : GroupSystem n} {x : Free n}, Strong.IsOrbit F.extended x.val B.t₁ B →
    Facts A r₁ u₀ B → ∀ e : LocalEdge B, strongPin B T u₀ e →
    impact e ≤ B.N^(-(2/3:ℝ)) ∧ e.initialScale⁻¹ ≤ B.N^(1/6:ℝ)

theorem radii (F : FlowData a T) (A : Calibration F.base) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) : ∀ᶠ n : ℕ in atTop, Radius F A r₁ u₀ n := by
  obtain ⟨R,_,_,_,_,raw⟩ := localPair_profile_bounds.{0} F.base r₁.β
  let W := max ((A.Cq/A.c)^2 + (2/T)*A.K2*R +
    A.qf*A.K3*(2+Real.log A.Cq)^2) A.theta
  have wp : 0 < W := A.tp.trans_le (le_max_right ..)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (hardpredict_eventually_power_inputs wp u₀.ap),eventually_ge_atTop (3:ℕ)] with n b hn
  intro B x o facts e strong
  have phys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := o
  have sc : 3 ≤ B.N := by rw [o.physical.size]; exact_mod_cast hn
  obtain ⟨P,q,c,_,cq,tm,l,th,_⟩ := (facts.edges _ strong).1
  have k := (raw phys facts.groups _ _ e.property.2.2).1 _ P.htau
  have b₀ : P.p ≤ R :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans k)
  have price : B.N^(7/10:ℝ) < B.totalWeight e.left e.right T u₀.A := by
    change _ < (B.pulseWeightMeasure e.left e.right T u₀.Tbar u₀.A).real univ at strong
    rwa [B.pulseWeightMeasure_real_univ e.left e.right P.h0 P.hsim P.hsep
      (show 0 < T from F.base.hT) u₀.tp u₀.ap sc (show B.t₁ ≤ T from phys.2.1)] at strong
  obtain ⟨k₂,k₃⟩ := Angles.constants P tm l c
  obtain ⟨_,_,qi,p⟩ := P.hardpredict_scales F.base.hT u₀.ap sc phys.2.1 b₀ wp (by
    unfold Profile.qFactor
    rw [cq,c,k₂,k₃]
    exact le_max_left ..) price (th.trans (le_max_right ..))
  rw [←o.physical.size] at b
  rw [q] at qi
  exact b P.p e.initialScale p qi

end
end CoulombR12.Rays
