import CoulombR12.PathPair.Paid
import CoulombR12.PairIntegral.Mass

/-! Three successive tests between two fixed phases. The two intermediate phases are integrated with Lebesgue measure. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathTriple
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (raw raw_m edge edge_m mass)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E A B : ℝ}

abbrev Triple := PhasePoint → PhasePoint → ℝ → ℝ → ℝ → ℝ≥0∞

def joint (f : Triple) (u : PhasePoint × PhasePoint × ℝ × ℝ × ℝ) :=
  f u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2

def Borel (f : Triple) := Measurable (joint f)

def slice (I : Set ℝ) (f : Triple) (z y : PhasePoint) (s t : ℝ) :=
  ∫⁻ v in I, f y z s t v

def phases (I : Set ℝ) (f : Triple) (z y : PhasePoint) :=
  ∫⁻ s in I, ∫⁻ t in I, slice I f z y s t

def total (I : Set ℝ) (f : Triple) := ∫⁻ z, ∫⁻ y, phases I f z y

variable {f g : Triple}

lemma mono (l : ∀ y z s t v, f y z s t v ≤ g y z s t v) (I : Set ℝ) :
    total I f ≤ total I g :=
  lintegral_mono (fun z => lintegral_mono (fun y => lintegral_mono (fun s =>
    lintegral_mono (fun t => lintegral_mono (l y z s t)))))

lemma Borel.make (b : Borel f) {Ω : Type*} [MeasurableSpace Ω]
    {Y Z : Ω → PhasePoint} {S U V : Ω → ℝ} (y : Measurable Y) (z : Measurable Z)
    (s : Measurable S) (t : Measurable U) (v : Measurable V) :
    Measurable fun w => f (Y w) (Z w) (S w) (U w) (V w) :=
  Measurable.comp (show Measurable (joint f) from b)
    (y.prodMk (z.prodMk (s.prodMk (t.prodMk v))))

lemma Borel.last (b : Borel f) (I : Set ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {Y Z : Ω → PhasePoint} {S U : Ω → ℝ} (y : Measurable Y) (z : Measurable Z)
    (s : Measurable S) (t : Measurable U) :
    Measurable fun w => slice I f (Z w) (Y w) (S w) (U w) :=
  (b.make (y.comp measurable_fst) (z.comp measurable_fst) (s.comp measurable_fst)
    (t.comp measurable_fst) measurable_snd).lintegral_prod_right'

lemma Borel.phases (b : Borel f) (I : Set ℝ) : Measurable (uncurry (phases I f)) := by
  have m : Measurable (uncurry fun w : PhasePoint × PhasePoint => fun s =>
      ∫⁻ t in I, slice I f w.1 w.2 s t) :=
    (b.last I measurable_fst.fst.snd measurable_fst.fst.fst
      measurable_fst.snd measurable_snd).lintegral_prod_right'
  exact m.lintegral_prod_right'

lemma Borel.cost (b : Borel f) (I : Set ℝ) :
    Measurable fun z => PairIntegral.cost I (slice I f z) :=
  (b.phases I).lintegral_prod_right'

lemma Borel.pair (b : Borel f) (I : Set ℝ) (z : PhasePoint) :
    PairIntegral.Borel (slice I f z) :=
  b.last I measurable_fst measurable_const measurable_snd.fst measurable_snd.snd

end
end CoulombR12.PathTriple
