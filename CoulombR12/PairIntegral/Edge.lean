import CoulombR12.PairIntegral.Joint

/-! Read the bin atom along the signed flight and identify the unrestricted pair price. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairIntegral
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

variable (F : FlowData a T) (i j : Bin n C)

def edge (x y : PhasePoint) (s : ℝ) :=
  atom C i.p i.q (coast F s x - coast F s y)

lemma edge_m {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → PhasePoint} {S : Ω → ℝ}
    (mx : Measurable X) (my : Measurable Y) (ms : Measurable S) :
    Measurable fun w => edge F i (X w) (Y w) (S w) :=
  (atom_m C i.p i.q).comp (((FreeDwell.coast_m F).comp (ms.prodMk mx)).sub
    ((FreeDwell.coast_m F).comp (ms.prodMk my)))

lemma edge_symm (x y : PhasePoint) (s : ℝ) :
    edge F i x y s = edge F i y x s := by
  have a : coast F s x - coast F s y ∈ Lag.box (C*i.p) (C*i.q) ↔
      coast F s y - coast F s x ∈ Lag.box (C*i.p) (C*i.q) := by
    simp only [Lag.box_mem,Prod.fst_sub,Prod.snd_sub]
    rw [norm_sub_rev,norm_sub_rev (coast F s x).2]
  simp only [edge,atom,indicator,a]

lemma active (h : edge F i x y s ≠ 0) :
    coast F s x - coast F s y ∈ Lag.box (C*i.p) (C*i.q) := by
  by_contra k
  apply h
  rw [edge,atom,indicator_of_notMem k]

lemma upper (x y : PhasePoint) (s : ℝ) :
    edge F i x y s ≤ ENNReal.ofReal ((i.p^3*i.q)⁻¹) :=
  indicator_le_self (Lag.box (C*i.p) (C*i.q)) (fun _ => ENNReal.ofReal ((i.p^3*i.q)⁻¹)) _

def raw (x z : PhasePoint) : Pair := fun y s t => edge F i x y s * edge F j y z t

lemma raw_m (x z : PhasePoint) : Borel (raw F i j x z) :=
  (edge_m F i measurable_const measurable_fst measurable_snd.fst).mul
    (edge_m F j measurable_fst measurable_const measurable_snd.snd)

lemma raw_rev (x y z : PhasePoint) (s t : ℝ) :
    raw F i j x z y s t = raw F j i z x y t s := by
  rw [raw,raw,edge_symm F i,edge_symm F j,mul_comm]

lemma integrate (x y z : PhasePoint) (s : ℝ) :
    (∫⁻ t in Icc (-a) T, raw F i j x z y s t) =
      edge F i x y s * W F C j.p j.q y z :=
  lintegral_const_mul _ (edge_m F j measurable_const measurable_const measurable_id)

lemma all_dates (x z : PhasePoint) :
    cost (Icc (-a) T) (raw F i j x z) = LaunchPrice.charge F i j x z := by
  rw [outer (raw_m ..),LaunchPrice.charge,FreeDwell.swap]
  simp_rw [integrate]
  rfl

end
end CoulombR12.PairIntegral
