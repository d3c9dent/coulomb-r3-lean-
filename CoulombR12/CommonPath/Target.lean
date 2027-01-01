import CoulombR12.CommonPath.Curve

/-! Bounded speed for the target chosen from the common initial collar. -/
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

variable (nonempty : U.Nonempty) (sh : Shared F w A C U i)
    (close : ∀ B ∈ U, dist p₀ (history B 0 i) ≤ grain n)

def limit (F : FlowData a T) (w : Coordinates.Range) (C : ℝ) :=
  spanR F.base w.β + 1 + F.C + C

include nonempty sh close in
theorem target (cp : 0 ≤ C) (hp : ‖p₀‖ ≤ spanR F.base w.β+1) :
    ∃ X, Tracks U i (factor F w 1) X ∧ Branch.Speed (fun t => (X t).1) T (limit F w C) := by
  obtain ⟨P,y⟩ := nonempty
  obtain ⟨g,sig⟩ := sh
  obtain ⟨D,Z,Λ,w₀,hn,hc,x,h⟩ := (sig _ y).1
  have ig := (sig _ y).2.2.int
  let Y : RoughLeg (Icc (-a) T) F.base.E g :=
    RoughLeg.ofSpatialFlow (Window.canonical F.toDensity) (Primitive.center F) ig.integrableOn p₀
  have j : Primitive.path Y 0 = p₀ := Unforced.zero F ig p₀
  refine ⟨trim F (Primitive.path Y),⟨trim_cont _ (Y.continuous_x.prodMk Y.continuous_v),?_⟩,?_⟩
  · intro B b t ht
    obtain ⟨_,_,_,_,_,_,_,k⟩ := (sig _ b).1
    rw [trim_eq _ _ (show t ∈ Icc 0 T from ⟨ht.1,ht.2.trans k.first.mem.2⟩)]
    exact advance (sig _ b) Y (left_mem_Icc.mpr k.pos.le) ht (by rw [j,one_mul];exact close _ b)
  have bound (u) (hu : u ∈ Icc (-a) T) : ‖Y.v u‖ ≤ limit F w C := by
    have k : ‖Y.v 0‖ ≤ spanR F.base w.β+1 := by
      change ‖(Primitive.path Y 0).2‖ ≤ _
      rw [j]
      exact (norm_snd_le _).trans hp
    exact (Primitive.speed Y (sig _ y).2.2 h.setup.size cp hu).trans
      (add_le_add_left (add_le_add_left k _) _)
  intro s hs t ht
  dsimp only
  rw [trim_eq _ _ hs,trim_eq _ _ ht]
  exact (Window.canonical F.toDensity).position_speed (Primitive.center F)
    ig.integrableOn p₀ bound ⟨s,(Primitive.center F).1.trans hs.1,hs.2⟩
    ⟨t,(Primitive.center F).1.trans ht.1,ht.2⟩

end
end CoulombR12.CommonPath
