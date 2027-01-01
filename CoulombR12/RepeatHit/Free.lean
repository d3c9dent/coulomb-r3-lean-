import CoulombR12.CommonPath.Path

/-! Launching the unforced comparison at an arbitrary physical time. -/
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

open CommonPath
theorem restrict_flow (F : FlowData a T) {g : ℝ → R3} (j : IntegrableOn g (Icc (-a) T))
    (k : IntegrableOn g (Icc 0 T)) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (Z : PhasePoint) :
    ((Window.canonical F.toDensity).flow (show s ∈ Icc (-a) T from ⟨(Primitive.center F).1.trans hs.1,hs.2⟩) j).atPhase Z t =
      ((Window.canonical F.toDensity).flow hs k).atPhase Z t := by
  have sub : Icc 0 T ⊆ Icc (-a) T := Icc_subset_Icc (Primitive.center F).1 le_rfl
  let U := (Window.canonical F.toDensity).flow (sub hs) j
  let L : RoughIntegralFlow 0 T s ((Window.canonical F.toDensity).phase g) :=
    ⟨U.atPhase,fun z => (U.continuousOn z).mono sub,fun z t h => U.equation z t (sub h)⟩
  have h := L.restart ((Window.canonical F.toDensity).flow hs k) hs hs
    (zero_le_one.trans (le_max_left (1:ℝ) (Window.canonical F.toDensity).lip))
    (fun _ c => (Window.canonical F.toDensity).phase_integrable k c) (fun t _ => (Window.canonical F.toDensity).phase_lipschitz g t) Z ht
  rw [L.initial hs] at h
  exact h.symm


lemma free (h : Fits F w A C B i 0) (hs : s ∈ Icc 0 B.t₁)
    (ht : t ∈ Icc 0 B.t₁) (d : dist p₀ (history B s i) ≤ r*grain n) :
    dist (F.toDensity.move s t p₀) (history B t i) ≤ factor F w r*grain n := by
  obtain ⟨_,_,_,_,_,_,_,k⟩ := h.1
  have a₀ : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans k.first.mem.2⟩
  have b₀ : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans k.first.mem.2⟩
  have m := Primitive.span k hs
  let Y : RoughLeg (Icc (-a) T) F.base.E 0 :=
    RoughLeg.ofSpatialFlow (Window.canonical F.toDensity) m integrableOn_zero p₀
  have j : Primitive.path Y s = p₀ :=
    ((Window.canonical F.toDensity).flow m (g:=0) integrableOn_zero).initial m p₀
  rw [F.toDensity.move_eq a₀ b₀]
  exact (congrArg (fun z => dist z (history B t i))
    (restrict_flow (g:=0) F integrableOn_zero integrableOn_zero a₀ b₀ p₀).symm).trans_le
    (advance h Y hs ht (by rw [j]; exact d))

end
end CoulombR12.RepeatHit
