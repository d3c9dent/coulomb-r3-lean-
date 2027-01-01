import CoulombR12.Exceptional.Dwell

/-! Recover a phase from two nearby observation times. The starting time
may be far away and on either side of the observation interval. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

open Local (localTime)
attribute [local irreducible] Force.go

def recover (P : Density T) := growth P * (|T| + 2*growth P)
lemma recover_pos (P : Density T) : 0 < recover P := by
  have := growth_pos P
  unfold recover
  positivity

theorem fixed_pos (P : Density T) (H : Force T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (short : |t-s| ≤ localTime P.M)
    (x v w : R3) :
    (14/15:ℝ) * |t-s| * dist v w ≤ dist (H.go P s t (x,v)).1 (H.go P s t (x,w)).1 := by
  rw [H.go_eq P hs ht,H.go_eq P hs ht,dist_eq_norm,dist_eq_norm]
  exact Local.flow_expansion (Window.canonical P) H.int hs ht short x v w

theorem recover_step (P : Density T) (H : Force T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (short : |t-s| ≤ localTime P.M)
    (z w : PhasePoint) :
    |t-s| * dist z w ≤ (|T| + 2*growth P) *
      (dist z.1 w.1 + dist (H.go P s t z).1 (H.go P s t w).1) := by
  have gp := growth_pos P
  have go := growth_one P (hs.1.trans hs.2)
  let v : PhasePoint := (z.1,w.2)
  let A := dist z.1 w.1
  let B := dist (H.go P s t z).1 (H.go P s t w).1
  have ap : 0 ≤ A := dist_nonneg
  have bp : 0 ≤ B := dist_nonneg
  have d : dist w v = A := by simp [v,Prod.dist_eq,A,dist_comm]
  have e : dist (H.go P s t w).1 (H.go P s t v).1 ≤ growth P*A := by
    rw [← d]
    exact (le_max_left ..).trans (H.dist_go P hs ht _ _)
  have b : (14/15:ℝ) * |t-s| * dist z.2 w.2 ≤ B+growth P*A :=
    (fixed_pos P H hs ht short z.1 z.2 w.2).trans
      ((dist_triangle _ (H.go P s t w).1 _).trans (add_le_add le_rfl e))
  change |t-s| * dist z w ≤ (|T| + 2*growth P)*(A+B)
  rw [Prod.dist_eq,mul_max_of_nonneg _ _ (abs_nonneg _)]
  refine max_le ?_ ?_
  · have l : |t-s| ≤ |T| := (abs_le.mpr
      ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩ : |t-s| ≤ T).trans (le_abs_self _)
    exact mul_le_mul (l.trans (le_add_of_nonneg_right (by positivity)))
      (le_add_of_nonneg_right bp) ap (by positivity)
  have q : B+growth P*A ≤ growth P*(A+B) := by nlinarith
  have h : |t-s| * dist z.2 w.2 ≤ 2*(growth P*(A+B)) := by
    linarith [b.trans q,mul_nonneg (abs_nonneg (t-s)) (dist_nonneg (x:=z.2) (y:=w.2))]
  exact h.trans (by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_left (abs_nonneg _))

theorem recover_phase (P : Density T) (H : Force T)
    (hu : u ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (short : |t-s| ≤ localTime P.M) (z w : PhasePoint) :
    |t-s| * dist z w ≤ recover P *
      (dist (H.go P u s z).1 (H.go P u s w).1 + dist (H.go P u t z).1 (H.go P u t w).1) := by
  have i := H.dist_go P hs hu (H.go P u s z) (H.go P u s w)
  rw [H.go_comp P hu hs hu,H.go_comp P hu hs hu,H.go_self P hu,H.go_self P hu] at i
  have b := recover_step P H hs ht short (H.go P u s z) (H.go P u s w)
  rw [H.go_comp P hu hs ht,H.go_comp P hu hs ht] at b
  refine (mul_le_mul_of_nonneg_left i (abs_nonneg _)).trans ?_
  rw [recover,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left b (growth_pos _).le

theorem recover_flights (P : Density T) (hu : u ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (short : |t-s| ≤ localTime P.M)
    (z w : PhasePoint) :
    |t-s| * dist (P.move 0 u z) (P.move 0 u w) ≤ recover P *
      (dist (P.move 0 s z).1 (P.move 0 s w).1 + dist (P.move 0 t z).1 (P.move 0 t w).1) := by
  have a := recover_phase P 0 hu hs ht short (P.move 0 u z) (P.move 0 u w)
  have h₀ := left_mem_Icc.mpr (hu.1.trans hu.2)
  rwa [Force.zero_go,P.move_comp h₀ hu hs,P.move_comp h₀ hu hs,
    P.move_comp h₀ hu ht,P.move_comp h₀ hu ht] at a

end Exceptional
end
end CoulombR12
