import CoulombR12.CycleVisit.Gain

/-! Persistence of a small box and the negative-date drift bound for its enlarged scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleVisit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag CycleLocal Returns
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleLong (trueTime)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d J E s t p q u v : ℝ} {P : V → PhasePoint}
  {F : FlowData a T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}
  {Z Z' : PhasePoint} {h : Layout D I} {i j : V} {Y : Config I}

def widen (F : FlowData a T) (E : ℝ) := E + gain F * (2*E)

lemma grow (F : FlowData a T) (e : 1 ≤ E) : E ≤ widen F E := by
  have ep : 0 < E := by linarith
  have a := gp F
  unfold widen
  exact le_add_of_nonneg_right (by positivity)

lemma persist (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (e : 1 ≤ E) (hu : 0 < u) (hv : 0 < v) (uv : u ≤ 2*v) (w : widen F E ≤ J)
    (m : coast F s Z - coast F s Z' ∈ box (E*u) (E*v))
    (l : |t-s| ≤ u/(8*v)) :
    coast F t Z - coast F t Z' ∈ box (16*J*u) (J*v) := by
  have ep : 0 < E := by linarith
  have jp := (grow F e).trans w
  have d : 0 ≤ gain F * (2*E) := mul_nonneg (gp F).le (by positivity)
  obtain ⟨x,y⟩ := box_mem.mp m
  have z : ‖coast F s Z - coast F s Z'‖ ≤ (2*E)*v := by
    rw [Prod.norm_def]
    exact max_le (x.trans (by nlinarith)) (y.trans (by nlinarith))
  let A := gain F * (2*E)
  have q : gain F * ‖coast F s Z - coast F s Z'‖ ≤ A*v :=
    (mul_le_mul_of_nonneg_left z (gp F).le).trans_eq (mul_assoc ..).symm
  change E + A ≤ J at w
  rw [box_mem]
  constructor
  · refine (norm_le_norm_sub_add _ (coast F s Z - coast F s Z').1).trans
      (le_trans (add_le_add ((travel F hs ht Z Z').trans (mul_le_mul_of_nonneg_right q
       (abs_nonneg _))) x) ?_)
    have c := (le_div_iff₀ (by positivity : 0 < 8*v)).mp l
    have g : A*v*|t-s| ≤ A*u := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (t-s)]) d
    nlinarith
  exact (norm_snd_le _).trans ((travel_bound F hs ht ..).trans (q.trans (by nlinarith)))

lemma signed (h : trueTime p q s) (m : t ∈ Icc (-a) T) (c : 0 ≤ q)
    (r : 0 ≤ R) (x : p ≤ 2*u) (y : δ*R ≤ 2*u) (z : v ≤ q+R)
    (w : |t-s| *q ≤ u) (a₀ : a ≤ 2*δ) (jp : 0 < J) :
    trueTime (16*J*u) (J*v) t := by
  intro ht
  have b : |t| *v ≤ 16*u := by
    have p₀ := (mul_nonneg (abs_nonneg (t-s)) c).trans w
    have g : |t| *q ≤ 3*u := by
      rcases lt_or_ge s 0 with e|e
      · have i := mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub t s) c
        nlinarith [h e]
      have i : |t| ≤ |t-s| := by rw [abs_of_neg ht,abs_of_nonpos (by linarith : t-s ≤ 0)];linarith
      linarith [(mul_le_mul_of_nonneg_right i c).trans w]
    have i : |t| ≤ 2*δ := by rw [abs_of_neg ht]; linarith [m.1]
    nlinarith [mul_le_mul_of_nonneg_left z (abs_nonneg t),mul_le_mul_of_nonneg_right i r]
  exact (show |t| *(J*v) = J*(|t| *v) by ring).trans_le
    ((mul_le_mul_of_nonneg_left b jp.le).trans_eq (by ring))

end
end CoulombR12.CycleVisit
