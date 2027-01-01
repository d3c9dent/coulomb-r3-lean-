import CoulombR12.CommonPath.Advance

/-! A single comparison flight for all witnesses, without choosing a maximal stopping time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CommonPath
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

def Tracks (U : Set (GroupSystem n)) (i : Fin n) (r : ℝ) (X : ℝ → PhasePoint) :=
  Continuous X ∧ ∀ B ∈ U, ∀ t ∈ Icc 0 B.t₁,
    dist (X t) (history B t i) ≤ r*grain n

def trim (_F : FlowData a T) (X : ℝ → PhasePoint) :=
  fun t => X (max 0 (min t T))

lemma trim_eq (F : FlowData a T) (X : ℝ → PhasePoint) (h : t ∈ Icc 0 T) :
    trim F X t = X t := by simp [trim,min_eq_left h.2,max_eq_right h.1]

lemma trim_cont (F : FlowData a T) {X : ℝ → PhasePoint} (m : ContinuousOn X (Icc (-a) T)) :
    Continuous (trim F X) := by
  have c : Continuous (fun t : ℝ => max 0 (min t T)) := by fun_prop
  exact m.comp_continuous c (fun t => ⟨(Primitive.center F).1.trans (le_max_left ..),
    max_le F.origin.2 (min_le_right ..)⟩)

def Shared (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (C : ℝ) (U : Set (GroupSystem n)) (i : Fin n) :=
  ∃ g, ∀ B ∈ U, Fits F w A C B i g

variable (nonempty : U.Nonempty) (sh : Shared F w A C U i)
    (hs : ∀ B ∈ U, s ∈ Icc 0 B.t₁)
    (close : ∀ B ∈ U, dist p₀ (history B s i) ≤ r*grain n)
include nonempty sh hs close in
lemma common :
    ∃ X, Tracks U i (factor F w r) X := by
  obtain ⟨P,y⟩ := nonempty
  obtain ⟨g,sig⟩ := sh
  obtain ⟨D,Z,Λ,w₀,hn,hc,x,h⟩ := (sig _ y).1
  have m := Primitive.span h (hs _ y)
  have ig := (sig _ y).2.2.int
  let Y : RoughLeg (Icc (-a) T) F.base.E g :=
    RoughLeg.ofSpatialFlow (Window.canonical F.toDensity) m ig.integrableOn p₀
  have j : Primitive.path Y s = p₀ :=
    ((Window.canonical F.toDensity).flow m ig.integrableOn).initial m p₀
  refine ⟨trim F (Primitive.path Y),trim_cont _ (Y.continuous_x.prodMk Y.continuous_v),?_⟩
  intro B b t ht
  obtain ⟨_,_,_,_,_,_,_,k⟩ := (sig _ b).1
  rw [trim_eq _ _ (show t ∈ Icc 0 T from ⟨ht.1,ht.2.trans k.first.mem.2⟩)]
  exact advance (sig _ b) Y (hs _ b) ht (by rw [j]; exact close _ b)

end
end CoulombR12.CommonPath
