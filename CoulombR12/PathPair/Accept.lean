import CoulombR12.SeparatedLaunch.Saving
import CoulombR12.MiddleLag.Total

/-! Both variants use a single measurable integrand. For a longer path no endpoint separation will be used. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathPair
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
open PairIntegral (Pair cost raw raw_m keep Borel kept_m Paid early close strip sep span)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E : ℝ}

variable (b₀ : Rules F C n) (i j : Bin n C)

def eligible (E : ℝ) (x y z : PhasePoint) (s t : ℝ) :=
  admitted b₀ i j x y z s t ∧ (gap n ≤ |t-s| ∨ sep n E x z)

def restricted (E : ℝ) (x z : PhasePoint) : Pair :=
  keep (fun y s t => eligible b₀ i j E x y z s t) (raw F i j x z)

lemma eligible_m {Ω : Type*} [MeasurableSpace Ω] {X Y Z : Ω → PhasePoint} {S U : Ω → ℝ}
    (E : ℝ) (mx : Measurable X) (my : Measurable Y) (mz : Measurable Z)
    (ms : Measurable S) (mt : Measurable U) :
    MeasurableSet {w | eligible b₀ i j E (X w) (Y w) (Z w) (S w) (U w)} :=
  (FreeLaunch.admitted_m b₀ i j mx my mz ms mt).inter
    ((measurableSet_le measurable_const (mt.sub ms).abs).union
      (measurableSet_le measurable_const (measurable_const.mul (mx.dist mz))))

lemma restricted_m {Ω : Type*} [MeasurableSpace Ω] {X Y Z : Ω → PhasePoint} {S U : Ω → ℝ}
    (E : ℝ) (mx : Measurable X) (my : Measurable Y) (mz : Measurable Z)
    (ms : Measurable S) (mt : Measurable U) :
    Measurable fun w => restricted b₀ i j E (X w) (Z w) (Y w) (S w) (U w) :=
  Measurable.ite (eligible_m b₀ i j E mx my mz ms mt)
    ((PairIntegral.edge_m F i mx my ms).mul (PairIntegral.edge_m F j my mz mt))
    measurable_const

lemma restricted_borel (E : ℝ) (x z : PhasePoint) :
    Borel (restricted b₀ i j E x z) :=
  restricted_m b₀ i j E measurable_const measurable_fst measurable_const
    measurable_snd.fst measurable_snd.snd

def major (E : ℝ) (x z : PhasePoint) : Pair := fun y s t =>
  strip (early i a T) (raw F i j x z) y s t +
    strip (early j a T) (raw F j i z x) y t s +
    strip (close F n C E x z) (raw F i j x z) y s t +
    MiddleLag.pair F i j x z y s t +
    SeparatedLaunch.far b₀ i j x z y s t

end
end CoulombR12.PathPair
