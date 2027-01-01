import CoulombR12.Fork.Shift
import CoulombR12.Fork.Terminal

/-! The upper volume of the thickened event contains exactly one copy of a three-dimensional ball of radius p. -/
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

def limit (P : Density T) (D R : ℝ) := 1 + (D+R+P.M*T)
def zone (P : Density T) (D R p : ℝ) (y : R3) :=
  ball y ((1+growth P)*p) ×ˢ ball (0:R3) (limit P D R)

lemma zone_meas (P : Density T) (D R p : ℝ) (y : R3) :
    MeasurableSet (zone P D R p y) := measurableSet_ball.prod measurableSet_ball

lemma launch_speed (h : Parent T D X) (ha : a ∈ Icc 0 T) (hv : ‖v‖ ≤ R) (x w : R3) :
    ‖(base X x a + (w,v)).2‖ ≤ D+R :=
  (norm_add_le _ _).trans (add_le_add (h.speed _ ha) hv)

lemma send_mem (h : Parent T D X) (ht : t ∈ Icc 0 T)
    (j : l ∈ ticket P X x R p r t y) (e : w ∈ ball (0:R3) p) :
    send P X x t (w,l) ∈ passing P X x p r t ∩ (univ ×ˢ zone P D R p y) := by
  obtain ⟨ha,b,g,i⟩ := j
  let f := base X x l.1 + (w,l.2)
  have v : P.move t l.1 (P.move l.1 t f) = f := P.inverse_move ha ht f
  change (l.1,P.move l.1 t f) ∈ _
  refine ⟨⟨ha,?_,?_⟩,trivial,?_,?_⟩
  · change ‖(P.move t l.1 (P.move l.1 t f)).1 - ((X l.1).1+x)‖ ≤ p
    rw [v]
    simpa [f,base] using (mem_ball_zero_iff.mp e).le
  · change r ≤ ‖(P.move t l.1 (P.move l.1 t f)).2 - (X l.1).2‖
    rw [v]
    simpa [f,base] using b
  · have u := move_bound P ha ht f (base X x l.1+(0,l.2))
    have d' : dist f (base X x l.1+(0,l.2)) < p := by
      simp only [f,dist_add_left,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
      exact e
    rw [Prod.dist_eq] at u
    apply Metric.mem_ball.mpr
    exact lt_of_le_of_lt (dist_triangle _ (child P X x l t).1 _)
      ((add_lt_add_of_lt_of_le (((le_max_left ..).trans u).trans_lt
        (mul_lt_mul_of_pos_left d' (growth_pos P))) i).trans_eq (by ring))
  · have j := P.speed ha ht (launch_speed h ha g x w)
    exact mem_ball_zero_iff.mpr (j.trans_lt (lt_add_of_pos_left _ zero_lt_one))

theorem thick (P : Density T) (h : Parent T D X) (ht : t ∈ Icc 0 T) (pp : 0 < p)
    (rp : 0 < r) (ru : r ≤ 1) (x y : R3) (R : ℝ) :
    volume (ball (0:R3) p) * volume (ticket P X x R p r t y) ≤
      ENNReal.ofReal (dwell (D+P.M*T) * p / r^2) * volume (zone P D R p y) := by
  rw [← Measure.prod_prod,← Measure.volume_eq_prod]
  refine le_trans ?_ (dwell_on P h ht pp.le rp ru x (zone_meas ..))
  rw [← (send_preserves P h.cont x ht).measure_preimage
    ((passing_meas P h.cont x p r t).inter (MeasurableSet.univ.prod (zone_meas ..))).nullMeasurableSet]
  exact measure_mono fun _ u => send_mem h ht u.2 u.1

end
end CoulombR12.Fork
