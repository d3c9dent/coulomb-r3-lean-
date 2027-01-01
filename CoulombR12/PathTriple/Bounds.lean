import CoulombR12.PathTriple.Three

/-! The three-edge price is uniform even on the diagonal. Both unrestricted speeds and fine bins are included. -/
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

open PathPair (restricted fee)
variable (b₀ : Rules F C n) (i j k : Bin n C) (x w : PhasePoint)

def term (F : FlowData a T) (C : ℝ) := fee F C 0 * mass F C
def price (F : FlowData a T) (C : ℝ) := term F C + (term F C + localCost F C)

lemma term_nn (F : FlowData a T) (cp : 1 ≤ C) : 0 ≤ term F C :=
  mul_nonneg (PathPair.fee_nn F cp _) (PairIntegral.mass_nn ..)

lemma price_nn (F : FlowData a T) (cp : 1 ≤ C) : 0 ≤ price F C :=
  add_nonneg (term_nn F cp) (add_nonneg (term_nn F cp) (localCost_nn F cp))

lemma one_paid :
    total (Icc (-a) T) (section₁ b₀ i j k x w) ≤ ENNReal.ofReal (term F C*pay n) :=
  last_bound F k w b₀.cp_pos.le b₀.np (PathPair.fee_nn F b₀.cp 0)
    (fun z => restricted b₀ i j 0 x z) (fun z => (PathPair.paid b₀ i j le_rfl x z).price)

lemma two_paid :
    total (Icc (-a) T) (section₂ b₀ i j k x w) ≤ ENNReal.ofReal (term F C*pay n) :=
  first_bound F i x b₀.cp_pos.le b₀.np (PathPair.fee_nn F b₀.cp 0)
    (fun y => restricted b₀ j k 0 y w) (last_m b₀ i j k x w)
    (fun y => (PathPair.paid b₀ j k le_rfl y w).price)

theorem three :
    total (Icc (-a) T) (path b₀ i j k x w) ≤ ENNReal.ofReal (price F C*pay n) := by
  have f := term_nn F b₀.cp
  have g := localCost_nn F b₀.cp
  by_cases h : fine i ∧ fine j
  · refine (mono (divide b₀ i j k x w) _).trans ?_
    rw [plus (first_m ..),plus (last_m ..)]
    refine (add_le_add (one_paid ..) (add_le_add (two_paid ..)
      (cluster_bound F i j k x w b₀.one b₀.cp h.1))).trans_eq ?_
    rw [PairIntegral.column b₀.np f g,PairIntegral.column b₀.np f (add_nonneg f g)]
    rfl
  have e (z : PhasePoint) : PairIntegral.cost (Icc (-a) T) (raw F i j x z) ≤
      ENNReal.ofReal (full F C*pay n) := by
    rw [PairIntegral.all_dates]
    exact (LaunchPrice.alternatives F i j x z b₀.one b₀.cp).resolve_right h
  refine (mono (path_bound b₀ i j k x w) _).trans
    ((last_bound F k w b₀.cp_pos.le b₀.np (PathPair.full_nn F b₀.cp) (fun z => raw F i j x z)
      e).trans (ENNReal.ofReal_le_ofReal ?_))
  apply mul_le_mul_of_nonneg_right _ (LaunchPrice.positive b₀.np).2.2.2.2.2.le
  exact (mul_le_mul_of_nonneg_right (le_max_left _ (PathPair.narrow F C 0))
    (PairIntegral.mass_nn F C)).trans (le_add_of_nonneg_right (add_nonneg f g))

end
end CoulombR12.PathTriple
