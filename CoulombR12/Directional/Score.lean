import CoulombR12.Directional.Arc

/-! Additivity of the directional form with a kinetic penalty. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Directional
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000

variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

def integrand (P : Density T) (r : ℝ) (f u : ℝ → R3) (t : ℝ) :=
  (1-r)*‖u t‖^2 + m P t (f t)

def score (P : Density T) (r : ℝ) (f u : ℝ → R3) (a b : ℝ) :=
  ∫ t in a..b, integrand P r f u t

theorem Arc.int (x : Arc f u a b) (P : Density T) (r : ℝ) (ha : 0 ≤ a) (hb : b ≤ T) :
    IntervalIntegrable (integrand P r f u) volume a b :=
  (x.vel.sq.const_mul _).add ((along P continuousOn_id x.cont
    (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc x.le)

theorem Arc.score_add (P : Density T) (r : ℝ) (x : Arc f u a b) (y : Arc g i b c)
    (e : f b = g b) (ha : 0 ≤ a) (hc : c ≤ T) :
    score P r (splice b f g) (splice b u i) a c =
      score P r f u a b + score P r g i b c := by
  unfold score
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((x.left g i).int P r ha (y.le.trans hc)) ((y.right e u).int P r (ha.trans x.le) hc)]
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le x.le
    exact fun _ h => by simp only [integrand,splice,ite_eq_left h.2.le]
  · apply intervalIntegral.integral_congr_Ioo_of_le y.le
    exact fun _ h => by simp only [integrand,splice,ite_eq_right h.1.not_ge]

theorem Arc.path_eq (x : Arc f u 0 S) (h : f 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 S) :
    path u t = f t := by
  rw [path,x.eq t ht,h,sub_zero]

theorem Arc.test (x : Arc f u 0 S) (h : f 0 = 0) (k : f S = 0) :
    Trial u S := ⟨x.vel,(x.path_eq h S (right_mem_Icc.mpr x.le)).trans k⟩

theorem Arc.score_eq (x : Arc f u 0 S) (P : Density T) (r : ℝ) (sT : S ≤ T) (h : f 0 = 0) :
    score P r f u 0 S = action P u S - r * kinetic u S := by
  rw [score,action,kinetic,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (x.vel.integrable P x.le sT) (x.vel.sq.const_mul _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le x.le]
  intro t ht
  simp only [integrand,value,x.path_eq h _ ht]
  ring

theorem Arc.nonneg (x : Arc f u 0 S) (h : f 0 = 0) (k : f S = 0)
    (sT : S ≤ T) (q : ∀ i, Trial i S → r * kinetic i S ≤ action P i S) :
    0 ≤ score P r f u 0 S := by
  rw [x.score_eq P r sT h]
  exact sub_nonneg.mpr (q _ (x.test h k))

end
end CoulombR12.Directional
