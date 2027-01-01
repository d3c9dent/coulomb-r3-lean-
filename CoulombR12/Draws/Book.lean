import CoulombR12.Draws.Core

/-! Borel readings on the stopped trajectories. The two conventions for the first minimizer agree. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Draws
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

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}

open TreeVolume (project)
open FirstEquality (forget project_core project_meas)
open Chords (clock)
open scoped CoulombR12.Volume
variable {E : Set (State n × Pins.Times n)} {R : Set (State n × Times q₀)}
    {z₁ : State n} {V : Set (Pins.Times n)}


open FirstEquality (Paths Fixed Known fixed_edge fixed_label)
open Passages.Angles (centre impact duration angle)
open Passages.Individual (signal magnitude Isolated)
variable {X Y₁ : Type} [MeasurableSpace X] [MeasurableSpace Y₁]
    {P₀ : X → GroupSystem n} {e : (x : X) → LocalEdge (P₀ x)}
    {c₁ : ∀ x, (P₀ x).cls = fun _ => 0} {t₀ u₀ : X → ℝ}



structure Book (F : FlowData a σ) (A : Graph.Settings) (P₀ : X → GroupSystem n) : Prop where
  read : Paths (Monitor.clock F) P₀
  len : a = A.Tbar
  orbit : ∀ x, Strong.IsOrbit F.extended (history (P₀ x) 0) (P₀ x).t₁ (P₀ x)

namespace Book
variable (s : Book F A P₀)
include s

lemma along (f : Y₁ → X) (m : Measurable f) : Book F A (P₀ ∘ f) :=
  ⟨s.read.along _ m,s.len,fun y => s.orbit (f y)⟩

lemma first (x : X) : centre (e x) = Pins.earliest (e x) := by
  have c := s.read.length (e x).left (e x).right x
  have l := Passages.first_spec (s.read.nn x) c
  have r := Pins.firstMin_spec (s.read.nn x) c
  exact le_antisymm (l.2.2 _ r.1.1 (r.1.2 _ l.1)) (r.2 ⟨l.1,l.2.1⟩)

lemma atCentre (v : Fixed e) : Measurable fun x => centre (e x) := by
  simp only [s.first (e:=e)]; exact s.read.tau v

lemma radial (v : Fixed e) : Measurable fun x => impact (e x) := by
  simp only [impact,s.first (e:=e)]; exact s.read.at_tau v

lemma duration_meas (v : Fixed e) : Measurable fun x => duration (e x) :=
  (s.radial v).div (s.read.scale_init v)

lemma theta (v : Fixed e) : Measurable fun x => angle (e x) :=
  measurable_const.div ((s.read.number.mul (s.radial v)).mul ((s.read.scale_init v).pow_const 2))

lemma height (v : Fixed e) : Measurable fun x => primary (e x) :=
  ((s.read.number.mul ((s.radial v).pow_const 2)).mul (s.read.scale_init v)).inv

lemma mark (v : Fixed e) (ψ : ℝ) : Known fun x => Marks.marked F.base ψ (e x) := by
  obtain ⟨i,j,l,r⟩ := v
  have m (i : Fin n) : Measurable fun x => history (P₀ x) 0 i :=
    (measurable_pi_apply i).comp s.read.start
  refine Known.congr (s:=fun x => Marks.mark F.base n ψ (history (P₀ x) 0 i) (history (P₀ x) 0 j))
    ((m i).prodMk (m j) (Initial.marked_meas F (n:ℝ) ψ)) ?_
  intro x
  rw [Marks.marked,(s.read.flow x).size,l,r]
  rfl

lemma pulse (v : Fixed e) {E₀ : X → Set ℝ}
    (m : MeasurableSet {z : X × ℝ | z.2 ∈ E₀ z.1}) :
    Measurable fun x => (Dates.physical F.base A (e x)).real (E₀ x) := by
  unfold Dates.physical
  rw [← s.len]
  exact s.read.pulseMass v A.A m

lemma mass (v : Fixed e) : Measurable fun x => Dates.mass F.base A (e x) :=
  s.pulse v (E₀:=fun _ => univ) MeasurableSet.univ

lemma band (v : Fixed e) (mt : Measurable t₀) (mu : Measurable u₀) :
    Known fun x => t₀ x ∈ Dates.band (e x) (u₀ x) :=
  Known.le (mt.sub (s.atCentre v)).abs (mu.mul (s.duration_meas v))

end Book

end
end CoulombR12.Draws
