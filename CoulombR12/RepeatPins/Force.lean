import CoulombR12.RepeatPins.Token

/-! The two ends of the heavy edge carry their common measured impulse and every other vertex is unforced. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatPins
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
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)
open Primitive (full high)
open TreeVolume (Ed label)
variable {u z : Fin n} {C₀ : ℝ} {J : Full n} {l : ℕ} {y₁ r₁ : H.verts}
open TreeVolume hiding tagged
open Measured (times points)
open PinMoment (pin)
open RepeatTree (Test Alone Floor)
open Primitive (Signal Accurate)
open CommonPath (Fits)
open Unforced (grain)
open Comparison (Facts)
open Volume (tagged paired)
variable {j₀ j₁ : Ed a₀.q} {z₁ p₀ : PhasePoint} {o : Bool} {L₁ : Volume.Shell a₀.q}
    {g₁ : Ed a₀.q → RoughPin} {J₁ : Set PhasePoint}
    {x₀ y₀ z₀ : H.verts} {q₀ : RoughPin}
    (r₀ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    (dat : Measured.Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L₁ (times g₁) (points g₁ z₁) B hn hc)
    (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (ok : MixedPins.room w cal A n)
    (low : ∀ j, -A.Tbar ≤ (g₁ j).1)
    (facts : Facts cal w A B) (acc : Accurate full F w A B)
    (ray : Rays.Ready F cal w A Λ M C n)
    (off : Interior.marks a₀ = ∅)

def pulse (a₀ : Specification.Route w H) (j₀ : Ed a₀.q) (T : ℝ)
    (i u z : Fin n) (q : RoughPin) :=
  if z = i ∨ z = u then Kick.force n T (orient a₀ j₀ z q) else 0

variable (test₁ : Test F A hn hc J i j u)
    (eq : label a₀.q j₀ = s(i,u)) (ne : i ≠ u)

include tr test₁ ne in
lemma hot (d : z = i ∨ z = u) :
    ∃ v, z ≠ v ∧ high full B T A z v ∧ s(z,v) = s(i,u) := by
  have g : high full B T A i u := by
    apply (ForceTree.reads tr ne).mpr
    exact (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ))
      (by norm_num [Primitive.full,h₀] : full.threshold ≤ 1-h₀)).trans_lt test₁.2.1
  rcases d with rfl|rfl
  · exact ⟨_,ne,g,rfl⟩
  exact ⟨_,ne.symm,ForceTree.reverse g,Sym2.eq_swap⟩

include tr test₁ acc in
lemma cold (m : z ∈ J.verts) (d : ¬(z = i ∨ z = u)) :
    CommonPath.Fits F w A C B z 0 := by
  refine ⟨⟨D,Z,Λ,w₀,hn,hc,x,tr⟩,acc,.inl ⟨rfl,?_⟩⟩
  intro v b p
  exact d ((Sym2.eq_iff.mp (test₁.2.2.1 _ m v b p)).imp And.left And.left)

include tr test₁ ne acc eq dat r₀ δ₀ term ok low facts ray in
theorem fixed (m : z ∈ J.verts) :
    CommonPath.Fits F w A C B z (pulse a₀ j₀ T i u z (g₁ j₀)) := by
  unfold pulse
  split
  next a =>
    obtain ⟨v,b,p,d⟩ := hot tr test₁ ne a
    have r := eq.trans d.symm
    obtain ⟨_,t,c,_⟩ := Unforced.pin r₀ dat δ₀ term ok low r p
    have y := (Rays.emit tr facts (ForceTree.hard tr b p) ray t c
      (labels_spec hn hc s(z,v) (by simpa using b))).1
    rw [←token r₀ dat δ₀ term ok r p]
    exact ⟨⟨D,Z,Λ,w₀,hn,hc,x,tr⟩,acc,.inr ⟨v,_,b,p,y,rfl,
      fun k kn r₁ l => r₁ (ForceTree.partner tr δ₀ term kn b l p)⟩⟩
  next a => exact cold tr acc test₁ m a

end
end CoulombR12.RepeatPins
