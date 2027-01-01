import CoulombR12.RepeatHit.Shot

/-! Physical launch prefixes for model paths shared across the fibre. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatHit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Primitive (full price Signal Accurate)
open Unforced (grain)
open TreeVolume (Ed)
open TreeVolume.Kick (shear_gap cast_sub)
open PinMoment (pin)
open Restoration (castPin segment)
open Seeds (internal)
variable {H : Full n} {a₀ : Specification.Route w H}
    {p₀ : PhasePoint} {g : ℝ → R3} {l : ℕ} {U : Set (GroupSystem n)}
open CommonPath (Tracks Fits step factor limit)
open Comparison (error)
open TreeVolume (here)
variable {X₁ X₂ : ℝ → PhasePoint} {b₀ : RoughPin} {o : Fin n}
    {c : ℝ} {γ : H.verts} {R : ℝ}

variable {r₁ : Comparison.Check F S c₀ d₁ D₁ 0 n}
    (h₁ : Tracks U o (step F w l) X₁)
    (h₂ : Tracks U i (factor F w 1) X₂)
    (mB : B ∈ U)
    (scale : Size F w l n)
    (cp : 0 ≤ C)

structure Tested (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ)
    (r₁ : Comparison.Check F S c₀ d₁ D₁ 0 n) (m₁ : ℕ) (B : GroupSystem n)
    (i j o : Fin n) : Prop where
  span : B.t₁ ∈ Icc 0 T
  free : Fits F w A C B j 0
  core : history B 0 j ∈ Initial.inner F S n
  speed : ∀ t ∈ Icc 0 B.t₁, ‖history B t j‖ ≤ spanR F.base w.β
  launch : ∃ X : Curve, r₁.accepted m₁ B.t₁ X ∧ EqOn X (B.x o) (Icc 0 B.t₁)
  target : ∃ X : Curve, r₁.accepted m₁ B.t₁ X ∧ EqOn X (B.x i) (Icc 0 B.t₁)

variable (verify : Tested F S w A C r₁ m₁ B i j o)
include verify scale h₁ h₂ mB in
lemma approved :
    (r₁.gate m₁).Prefix X₁ 0 (fun t => (X₂ t).1) B.t₁ := by
  obtain ⟨X,g,f⟩ := verify.launch
  obtain ⟨Y,p,q⟩ := verify.target
  refine r₁.on_prefix (V₂:=X₂) verify.span g p ?_ ?_ (by simp [Jump.width])
  · intro t h
    rw [f h]
    have v := h₁.2 _ mB _ h
    rw [Prod.dist_eq] at v
    exact (le_max_left ..).trans (v.trans (scale.allowed (by linarith)))
  intro t h
  rw [q h]
  have v := h₂.2 _ mB _ h
  rw [Prod.dist_eq] at v
  exact (le_max_left ..).trans (v.trans (scale.allowed (by
    have p : factor F w 1 ≤ step F w l := CommonPath.step_mono F w (Nat.zero_le l)
    linarith)))

end
end CoulombR12.RepeatHit
