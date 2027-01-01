import CoulombR12.DoubleLaunch.Flight

/-! The forced cut with zero bridge force is the actual pair of free flights through the two readings. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DoubleLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit far margin margin₂)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ ν : Measure R3} {U : Set (RoughPin × RoughPin)}
    {z : Fin n} {f : RoughPin} {u : ℝ}
    {line : Bool} {G : Density T}

lemma transport (G : Density T) (ap : 0 ≤ a) (hs : s ∈ Icc (-a) T)
    (s₀ : 0 ≤ s) (ht : t ∈ Icc 0 T) (y : PhasePoint) :
    ((Window.canonical G).flow hs (g:=fun _ => 0) integrableOn_zero).atPhase y t =
      G.move s t y := by
  let B := Window.canonical G
  let g : ℝ → R3 := fun _ => 0
  have k : IntegrableOn g (Icc 0 T) := integrableOn_zero
  have m : s ∈ Icc 0 T := ⟨s₀,hs.2⟩
  have sub : Icc 0 T ⊆ Icc (-a) T := Icc_subset_Icc (neg_nonpos.mpr ap) le_rfl
  let U := B.flow hs (g:=g) integrableOn_zero
  let L : RoughIntegralFlow 0 T s (B.phase g) :=
    ⟨U.atPhase,fun z => (U.continuousOn z).mono sub,fun z v h => U.equation z v (sub h)⟩
  have h := L.restart (B.flow m k) m m (zero_le_one.trans (le_max_left (1:ℝ) B.lip))
    (fun _ c => B.phase_integrable k c) (fun v _ => B.phase_lipschitz g v) y ht
  rw [L.initial m] at h
  rw [G.move_eq m ht]
  exact h.symm

def chain (G : Density T) (X : ℝ → PhasePoint) (x : PhasePoint) (hs : s ∈ Icc (-a) T) :
    RoughActualCut (Window.canonical G) (-a) T :=
  ⟨s,hs,Fork.base X x.1 s,s,hs,0,fun _ => 0,integrableOn_zero,fun _ => 0,
    integrableOn_zero,x.2,fun _ => 0,integrableOn_zero⟩

lemma chain_eq (G : Density T) (X : ℝ → PhasePoint) (x : PhasePoint) (ap : 0 ≤ a)
    (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T) (s₀ : 0 ≤ s) (t₀ : 0 ≤ t)
    (v : PhasePoint) :
    (chain G X x hs).cut ht v =
      fly G (fly G X (s,x.1,v.1)) (t,x.2,v.2) 0 := by
  have m : t ∈ Icc 0 T := ⟨t₀,ht.2⟩
  have e := left_mem_Icc.mpr (t₀.trans ht.2)
  simp only [RoughActualCut.cut,RoughActualCut.secondPhase,RoughActualCut.parent,
    RoughActualCut.bridgePhase,RoughActualCut.firstPhase,chain,add_zero,
    RoughIntegralFlow.initial _ hs,transport G ap ht t₀ e,transport G ap hs s₀ m]
  rfl

end
end CoulombR12.DoubleLaunch
