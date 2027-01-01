import CoulombR12.Launch.Record
import CoulombR12.Launch.Velocity

/-! Fixed-parent payment. Both dates may come in either order and the
relative phase bound is imposed only at one date. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace LaunchTest
open Returns Exceptional
variable {T R s t u a d p q r A c η δ L C D b : ℝ} {P : Density T} {K K' : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {Z X Y : Curve} {n m : ℕ} {z : PhasePoint}
attribute [local irreducible] Density.move

variable {Q : ℝ} {w : PhasePoint}

def marked (P : Density T) (K : Set PhasePoint) (z : PhasePoint) (d p Q : ℝ) :=
  {w | (w,z) ∈ Chart.visitsTwo P 0 K d p p Q}

def speed (P : Density T) (Q : ℝ) := 2*growth P*Q

lemma speed_pos (P : Density T) (qp : 0 < Q) : 0 < speed P Q :=
  mul_pos (mul_pos (by norm_num) (growth_pos P)) qp

lemma speed_le (tn : 0 ≤ T) (qp : 0 < Q) : Q ≤ speed P Q :=
  le_mul_of_one_le_left qp.le (by linarith [growth_one P tn])

lemma control (m : w ∈ marked P K z d p Q) (qp : 0 < Q)
    (ha : a ∈ Icc 0 T) : dist (P.move 0 a w) (P.move 0 a z) ≤ speed P Q := by
  obtain ⟨_,_,⟨u,hu,k⟩,_⟩ := m
  simpa only [Force.zero_go,speed] using
    Chart.all_times (H:=(0:Force T)) (by simpa using qp.le : (0:Force T).cost ≤ Q) hu k ha

theorem mark_hit {E : Set Launch} (qp : 0 < Q)
    (h : ∀ w ∈ marked P K z d p Q, ∀ a ∈ Icc 0 T, ∀ t ∈ Icc 0 T, d/2 ≤ |a-t| →
      dist (P.move 0 a w).1 (P.move 0 a z).1 ≤ 2*p →
      dist (P.move 0 t w).1 (P.move 0 t z).1 ≤ p →
        (a,(P.move 0 a w).2) ∈ E) :
    marked P K z d p Q ⊆ hit P (ordinary P z) d p (speed P Q) E := by
  intro w m
  obtain ⟨s,hs,t,ht,g,i,j⟩ := m.2.2.2
  refine ⟨s,hs,t,ht,g,?_⟩
  intro a ha l b
  have y := Chart.gap_move P 0 0 (w,z) hs ha (Q:=speed P Q)
    (fun u hu => by rw [Force.zero_go]; exact (le_max_right _ _).trans (control m qp hu))
  have r := y.trans ((add_le_add i b).trans_eq (show p+p=2*p by ring))
  simp only [Chart.gap,Force.zero_go] at r j
  exact ⟨r,h w m a ha t ht l r j⟩

theorem mark_event (qp : 0 < Q) (k : buffer K K' (growth P*(2*p)))
    (b : growth P*(2*p)+p ≤ q) :
    marked P K z d p Q ⊆ hit P (ordinary P z) d p (speed P Q)
      (event P K' (d/2) q T (ordinary P z) (ordinary P z)) := by
  refine mark_hit qp ?_
  intro w m a ha t ht e g u
  refine ⟨ha,ha.2,contact_transfer (x:=(P.move 0 a w).1) ha g k b ?_⟩
  have o := left_mem_Icc.mpr (ha.1.trans ha.2)
  refine ⟨t,ht,ht,?_,by rwa [abs_sub_comm],?_⟩
  · change P.move a 0 (P.move 0 a w) ∈ K
    rw [P.inverse_move o ha]
    exact m.1
  change dist (P.move a t (P.move 0 a w)).1 (P.move 0 t z).1 ≤ p
  rwa [P.move_comp o ha ht]

theorem improved (dp : 0 < d) (pp : 0 < p) (qp : 0 < Q) (tn : 0 ≤ T)
    (small : p ≤ Q) (k : buffer K K' (growth P*(2*p))) (b : growth P*(2*p)+p ≤ q)
    (r : Range K' L) (u : ordinary P z ∈ good P D q n)
    (h : test P K' L (d/2) D n q (ordinary P z) T ≤ A) :
    volume (marked P K z d p Q) ≠ ⊤ ∧
      min (d/4) 1 * volume.real (marked P K z d p Q) ≤
        8*unitBallVolumeR3*p^2*speed P Q*A := by
  have m := event_meas P r.closed (d/2) q T (ordinary P z) (ordinary P z)
  have i := reg_volume P r (d/2) q T (ordinary P z) (ordinary P z)
  have l := (reg_le u).trans h
  have f := i.trans_ne ENNReal.ofReal_ne_top
  have y := duration_le dp pp (speed_pos P qp) (by norm_num : (0:ℝ)<1)
    (by rw [one_mul]; exact small.trans (speed_le tn qp)) m f
    (fun _ w => w.1) (mark_event qp k b)
  rw [mul_one] at y
  refine ⟨y.1,y.2.trans (mul_le_mul_of_nonneg_left ?_
    (by positivity [unitBallVolumeR3_nonneg,speed_pos P qp]))⟩
  rw [measureReal_def,i,ENNReal.toReal_ofReal (show 0 ≤ reg P K' L (d/2) q T (ordinary P z)
    (ordinary P z) from measureReal_nonneg)]
  exact l

end LaunchTest
end
end CoulombR12
