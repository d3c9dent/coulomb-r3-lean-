import CoulombR12.PathTriple.Arc

/-! At fixed first time integrate out the first two tests and retain the final moving time window. -/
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

variable (F : FlowData a T) (i j k : Bin n C) (x w : PhasePoint)

def cluster : Triple := fun y z s t v =>
  raw F i j x z y s t * short F k w z s v

lemma cluster_m : Borel (cluster F i j k x w) :=
  ((edge_m F i measurable_const measurable_fst measurable_snd.snd.fst).mul
    (edge_m F j measurable_fst measurable_snd.fst measurable_snd.snd.snd.fst)).mul
      (short_m F k w measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd.snd)

lemma cluster_slice (z y : PhasePoint) (s t : ℝ) :
    slice (Icc (-a) T) (cluster F i j k x w) z y s t =
      raw F i j x z y s t * arc F k w z s :=
  lintegral_const_mul _ (short_m F k w measurable_const measurable_const measurable_id)

lemma cluster_inner (z : PhasePoint) (s : ℝ) :
    (∫⁻ y, ∫⁻ t in Icc (-a) T, slice (Icc (-a) T) (cluster F i j k x w) z y s t) =
      FreeDwell.inner F C i.p i.q j.p j.q x z s * arc F k w z s := by
  simp_rw [cluster_slice,lintegral_mul_const' _ _ (arc_ne F k w z s),PairIntegral.integrate]
  rfl

def amount := constant F C * ((j.p⁻¹)^2*j.q/i.q)

lemma amount_nn (cp : 1 ≤ C) : 0 ≤ amount F i j := by
  unfold amount
  positivity [FreeDwell.constant_pos F (zero_lt_one.trans_le cp),j.qp,i.qp]

lemma cluster_phase (cp : 1 ≤ C) (z : PhasePoint) :
    (∫⁻ y, phases (Icc (-a) T) (cluster F i j k x w) z y) ≤
      ∫⁻ s in Icc (-a) T, ENNReal.ofReal (amount F i j) * arc F k w z s := by
  have h := (cluster_m F i j k x w).pair (Icc (-a) T) z
  change PairIntegral.cost (Icc (-a) T) (slice (Icc (-a) T) (cluster F i j k x w) z) ≤ _
  rw [PairIntegral.outer h]
  refine setLIntegral_mono' measurableSet_Icc (fun s hs => ?_)
  rw [cluster_inner,amount,←FreeDwell.amount_eq F C i.pp i.qp j.pp j.qp]
  exact mul_le_mul_left (FreeDwell.slice hs cp i.pp i.qp j.pp j.qp j.up _ _) _

end
end CoulombR12.PathTriple
