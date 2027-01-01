import CoulombR12.Rays.Token

/-! Uniform Kepler impulse approximation on the physical prefix. The upper measure only needs the single-variable admission conditions. The error stays in the history. -/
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

structure Impulse (B : GroupSystem n) (a T C : ℝ) (i j : Fin n) (p : RoughPin) : Prop where
  valid : p ∈ Kick.admitted B.N a T C
  close : (∫ t in Ioc 0 B.t₁, ‖bulkPairForce B i j t - Kick.force B.N T p t‖) ≤
    B.N^(-(1/8:ℝ))

def Impact (F : FlowData a T) (A : Calibration F.base) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) (C₇ C : ℝ) (n : ℕ) :=
  ∀ {B : GroupSystem n} {x : Free n}, Strong.IsOrbit F.extended x.val B.t₁ B →
    Facts A r₁ u₀ B → ∀ e : LocalEdge B, strongPin B T u₀ e →
    Angles.secondary e (cell T F.C) ≤ 1 → ∀ t ∈ Icc (-u₀.Tbar) B.t₁,
    -roughDelta B.N ≤ t → B.r e.left e.right (max t 0) ≤ C₇ * impact e →
    Impulse B a T C e.left e.right (Kick.token B e.left e.right t)

theorem impulse (F : FlowData a T) {A : Calibration F.base} (r₁ : Coordinates.Range) (u₀ : Graph.Settings)
    (supply : A.Supply.{0} r₁.β) (bt : u₀.Tbar ≤ 1) (cp : 0 ≤ C₇) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Impact F A r₁ u₀ C₇ C n := by
  obtain ⟨R,hR,N₀,run⟩ := Calibration.hard supply u₀.tp bt u₀.ap cp
  filter_upwards [eventually_ge_atTop (Kick.budget (gauge A) 1 R)] with C c
  have b := Kick.enough hR c
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop N₀,
    eventually_ge_atTop 1] with n ge hn
  intro B x o facts e strong k t ht post hit
  have phys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := o
  have n₁ : 1 ≤ B.N := by rw [o.physical.size]; exact_mod_cast hn
  rw [←o.physical.size] at ge
  obtain ⟨ap,iso,sig⟩ := facts.edges e strong
  obtain ⟨lo,hi,width,Z,zt,zn,zx,zv,mass,err,right,left⟩ :=
    run phys facts.groups e iso k ge strong sig t ht hit
  obtain ⟨P,q,_⟩ := ap
  have tm : max t 0 ∈ Icc 0 B.t₁ := ⟨le_max_right ..,max_le ht.2
    (P.htau.1.trans P.htau.2)⟩
  have launch := phase (T:=T) P tm o.2.1 zt zn zx zv
  rw [zn] at mass right left
  rw [←displacement] at width
  have ray : Kick.Ray B.N T (gauge A) R e.initialScale (Kick.token B e.left e.right t) Z := by
    refine ⟨launch,?_,?_,width,mass,right,left⟩
    · rw [Kick.token_speed]; exact lo
    rw [Kick.token_speed]; exact hi
  refine ⟨ray.allow b n₁ (q ▸ P.hQ) post a,?_⟩
  rw [intervalIntegral.integral_of_le (tm.1.trans tm.2)] at err
  apply le_trans _ err
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [bulkPairForce,launch.force_eq,indicator_of_mem
    (Ioc_subset_Ioc le_rfl (show B.t₁ ≤ T from o.2.1) ht),
    ←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr B.hN)]

end
end CoulombR12.Rays
