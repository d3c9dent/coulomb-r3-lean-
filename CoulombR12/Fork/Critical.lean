import CoulombR12.Fork.Good
import CoulombR12.Fork.Rows

/-! Singular first branch. The second branch's integrated launch bound is applied at fixed time and fixed first velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

abbrev Timed := (ℝ × R3) × Launch

def window (T R : ℝ) := Icc (0:ℝ) T ×ˢ ball (0:R3) (R+1)
lemma win_meas (T R : ℝ) : MeasurableSet (window T R) := measurableSet_Icc.prod measurableSet_ball
def size (R : ℝ) := (R+1)^3*unitBallVolumeR3
lemma size_nn (rn : 0 ≤ R) : 0 ≤ size R :=
  mul_nonneg (by positivity) unitBallVolumeR3_nonneg
lemma win_cost (tn : 0 ≤ T) (rn : 0 ≤ R) :
    volume (window T R) = ENNReal.ofReal (T*size R) := by
  rw [window,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,sub_zero,ball_eq _ (by positivity),
    ENNReal.ofReal_mul tn]
  rfl
lemma fits {v : R3} (g : ‖v‖ ≤ R) : v ∈ ball (0:R3) (R+1) :=
  mem_ball_zero_iff.mpr (g.trans_lt (lt_add_one _))

def aims (P : Density T) (X Y : ℝ → PhasePoint) (x y : R3) (R p r a : ℝ)
    (b : Timed) :=
  (a,b.1.2) ∈ ticket P X x R p r b.1.1 (child P Y y b.2 b.1.1).1 ∧
  b.2 ∈ ticket P Y y R p r b.1.1 (child P X x (a,b.1.2) b.1.1).1 ∧ b.1.1 ∈ Icc 0 T

variable {S : Set Timed}

def tested (k : Leg P) (R δ : ℝ) :=
  critical k (2*δ) ∩ (univ ×ˢ ball (0:R3) (R+1))

lemma tested_meas (k : Leg P) (R δ : ℝ) : MeasurableSet (tested k R δ) :=
  (critical_meas k _).inter (MeasurableSet.univ.prod measurableSet_ball)

lemma tested_cost (g : BadLength P C) (k : Leg P) (rn : 0 ≤ R) (dn : 0 ≤ δ) :
    volume (tested k R δ) ≤ ENNReal.ofReal (C*(2*δ)) * ENNReal.ofReal (size R) := by
  have v := g k (2*δ) (by positivity) (velocities (R+1))
  rw [velocities,Measure.restrict_apply_univ,ball_eq _ (by positivity),
    ← Measure.restrict_univ (μ:=(volume : Measure ℝ)),Measure.prod_restrict,
    Measure.restrict_apply (critical_meas _ _)] at v
  exact v

lemma critical_bound (g : BadLength P C) (h : Parent T D Y) (ha : a ∈ Icc 0 T)
    (pp : 0 < p) (rp : 0 < r) (ru : r ≤ 1) (rn : 0 ≤ R) (dn : 0 ≤ δ)
    (m : MeasurableSet S) (e : ∀ z ∈ S, aims P X Y x y R p r a z)
    (b : ∀ z ∈ S, z.1 ∈ critical (cut P X x ha) (2*δ)) :
    volume S ≤ ENNReal.ofReal (density P D R * p / r^2) *
      (ENNReal.ofReal (C*(2*δ)) * ENNReal.ofReal (size R)) := by
  rw [Measure.volume_eq_prod]
  refine le_trans (rows m (tested_meas _ _ _) (fun z v =>
    ⟨b z v,trivial,fits (e z v).1.2.2.1⟩) ?_) (mul_le_mul_right (tested_cost g _ rn dn) _)
  intro l j
  exact (measure_mono (fun w v => (e (l,w) v).2.1)).trans
    (fixed_volume P h j.1.1 pp rp ru rn y (child P X x (a,l.2) l.1).1)

end
end CoulombR12.Fork
