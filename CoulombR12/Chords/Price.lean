import CoulombR12.Chords.Chord
import CoulombR12.Chords.Tree

/-! Projection of retained graph masses without requiring densities for atomic clocks. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Chords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open SimpleGraph Reduction
open FirstEquality (retained)
open Coordinates.Range (Given Mode)
open CoulombR12.Ordering (Result Permit)
variable {J₁ : H.coe.Subgraph} {ξ : J₁.verts} {opt : Option (Sym2 J₁.verts)}
    {G : SimpleGraph H.verts}
open FirstEquality (omitted project_times mem_label)
open TreeVolume (Ed Times label project)
open CoulombR12.Passages.Graph (sums)
variable {μ : Sym2 (Fin n) → Measure ℝ} {E : Set (Pins.Times n)} {R : Set (Times q₀)}
    {l : ℕ} {f : Sym2 (Fin n) → LocalEdge P} {a₀ : ℕ → ℝ}
    (sch : Dates.Schedule cal A w.p d M P)
variable {W : ℝ} {B₁ : ℝ≥0∞} {D₀ : Finset (Ed q₀)}
    (slot : i ≤ w.g) (zeta : A.ζ = w.ζ)

def retainedMass (B : VlasovBackground) (A : Graph.Settings) (w : Coordinates.Range)
    (i : ℕ) (M : ℝ) (f : Sym2 (Fin n) → LocalEdge P) (H : Full n)
    (a₀ : ℕ → ℝ) (W : ℝ) (E : Set (Pins.Times n)) :=
  ENNReal.ofReal (Pins.retainedCost (flags B A.ψ f) a₀ ((n:ℝ)^A.ζ) (sums B A f P.t₁) H / W) *
    Pins.timeProduct (clock B A w i M f) H E

def headCost (B : VlasovBackground) (A : Graph.Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (H : Full n) (a₀ : ℕ → ℝ) :=
  ENNReal.ofReal (40^H.edgeSet.ncard * a₀ (Pins.rankH (flags B A.ψ f) H))

def treeMass (B : VlasovBackground) (A : Graph.Settings) (w : Coordinates.Range)
    (i : ℕ) (M : ℝ) (f : Sym2 (Fin n) → LocalEdge P) (q₀ : Branch H)
    (R : Set (Times q₀)) := Measure.pi (clock B A w i M f ∘ label q₀) R

include sch in
theorem reduce_cost (s : q₀.tree ≤ H.coe) (i : ℕ) (mr : MeasurableSet R)
    (sub : ∀ t ∈ E, project q₀ t ∈ R)
    (b : ENNReal.ofReal (capFactor ((n:ℝ)^A.ζ) (sums B A f P.t₁) H *
        (∏ e ∈ omitted q₀, sums B A f P.t₁ e) / W) ≤ B₁)
    (pos : ∀ j, 0 ≤ a₀ j) :
    retainedMass B A w i M f H a₀ W E ≤ headCost B A f H a₀ * B₁ * treeMass B A w i M f q₀ R := by
  apply le_trans (mul_le_mul_right (projection_le sch s i mr sub) _)
  unfold treeMass
  rw [←mul_assoc]
  apply mul_le_mul_left
  refine le_trans ?_ (mul_le_mul_right b _)
  have p : 0 ≤ 40^H.edgeSet.ncard * a₀ (Pins.rankH (flags B A.ψ f) H) :=
    mul_nonneg (by positivity) (pos _)
  have r : 0 ≤ ∏ e ∈ omitted q₀, sums B A f P.t₁ e :=
    Finset.prod_nonneg fun e _ => (sch.setup.total_pos B A (f e) ⟨sch.date.le,le_rfl⟩).le
  rw [headCost,←ENNReal.ofReal_mul p,mul_comm (ENNReal.ofReal (_ / W)),←ENNReal.ofReal_mul r,
    Pins.retainedCost,Pins.outerWeight]
  apply le_of_eq
  congr 1
  ring

lemma exterior_le (n : ℕ) {U : Finset (Sym2 (Fin n))} (a : ℝ)
    (g : Sym2 (Fin n) → ℝ) (nn : ∀ j, 0 ≤ g j) :
    ∏ e ∈ U, min (g e) ((n:ℝ)^a) ≤ (n:ℝ)^(a*(U.card:ℝ)) := by
  rw [Real.rpow_mul (by positivity : (0:ℝ) ≤ n),Real.rpow_natCast,←Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun e _ => le_min (nn e) (by positivity)) (fun _ _ => min_le_right ..)

end
end CoulombR12.Chords
