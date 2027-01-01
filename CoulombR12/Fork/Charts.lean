import CoulombR12.Fork.Shift
import CoulombR3.Section2.RoughActualDensity

/-! Velocity charts for the first branch. The good part has a cubic spatial bound at a fixed time. -/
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

def singular (B : R3 →L[ℝ] R3) (δ : ℝ) := ∃ u : R3, u ≠ 0 ∧ ‖B u‖ ≤ δ * ‖u‖

def price (L R : ℝ) := (12*R*(1+L)+1)^3 * 4^3 * unitBallVolumeR3

lemma price_nn (ln : 0 ≤ A) (rn : 0 ≤ R) : 0 ≤ price A R := by
  have := unitBallVolumeR3_nonneg
  unfold price
  positivity

lemma single_chart {f : R3 → R3} {S : Set R3} {L : ℝ}
    (j : ∀ x ∈ S, ∀ y ∈ S, ‖f y - f x - (fderiv ℝ f x) (y-x)‖ ≤ L*‖y-x‖^2)
    (ln : 0 ≤ L) (dp : 0 < δ) (h : L*q < δ)
    (d : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ q)
    (good : ∀ x ∈ S, ¬singular (fderiv ℝ f x) (2*δ))
    (a : ∀ x ∈ S, dist (f x) w ≤ p) {x y : R3} (i : x ∈ S) (k : y ∈ S) :
    dist y x ≤ 2*p/δ := by
  have b : 2*δ*‖y-x‖ ≤ ‖fderiv ℝ f x (y-x)‖ := by
    by_cases e : y-x = 0
    · simp [e]
    exact (lt_of_not_ge fun b => good x i ⟨_,e,b⟩).le
  have c := (mul_le_mul_of_nonneg_left (d x i y k) ln).trans h.le
  have s := (dist_triangle_right (f y) (f x) w).trans (add_le_add (a y k) (a x i))
  rw [dist_eq_norm] at s
  have v := norm_sub_norm_le (fderiv ℝ f x (y-x)) (f y-f x)
  rw [norm_sub_rev (fderiv ℝ f x (y-x))] at v
  rw [dist_eq_norm,le_div_iff₀ dp]
  linarith [j x i y k,mul_le_mul_of_nonneg_right c (norm_nonneg (y-x))]

theorem good_volume {f : R3 → R3} {S : Set R3} {L : ℝ}
    (j : ∀ x y, ‖f y - f x - (fderiv ℝ f x) (y-x)‖ ≤ L*‖y-x‖^2)
    (ln : 0 ≤ L) (dp : 0 < δ) (du : δ ≤ 1) (rn : 0 ≤ R) (pp : 0 < p)
    (b : ∀ x ∈ S, ‖x‖ ≤ R)
    (g : ∀ x ∈ S, ¬singular (fderiv ℝ f x) (2*δ))
    (a : ∀ x ∈ S, dist (f x) w ≤ p) :
    volume S ≤ ENNReal.ofReal (price L R * p^3 / δ^6) := by
  obtain ⟨q,n,U,h,_,cov,d,e⟩ := rough_good_cut_charts rn ln dp du
  let B (i : Fin n) := S ∩ U i
  let C := (4*p/δ)^3 * unitBallVolumeR3
  have u := unitBallVolumeR3_nonneg
  have cp : 0 ≤ C := by unfold C; positivity
  have sub : S ⊆ ⋃ i, B i := by
    intro x k
    obtain ⟨i,t⟩ := mem_iUnion.mp (cov (mem_closedBall_zero_iff.mpr (b x k)))
    exact mem_iUnion.mpr ⟨i,k,t⟩
  have v (i : Fin n) : volume (B i) ≤ ENNReal.ofReal C := by
    rcases (B i).eq_empty_or_nonempty with l|⟨x,k⟩
    · simp [l]
    have c : B i ⊆ ball x (4*p/δ) := by
      intro y t
      have z := single_chart (S:=B i) (fun x _ y _ => j x y) ln dp h
        (fun x hx y hy => d i x hx.2 y hy.2) (fun _ h => g _ h.1)
        (fun _ h => a _ h.1) k t
      exact mem_ball.mpr (z.trans_lt (div_lt_div_of_pos_right (by linarith) dp))
    refine (measure_mono c).trans_eq ?_
    rw [← ofReal_measureReal measure_ball_lt_top.ne,volume_real_ball_R3 _ (by positivity)]
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le volume B).trans
    ((Finset.sum_le_sum fun i _ => v i).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right e cp).trans_eq
    (by unfold price C; ring))

end
end CoulombR12.Fork
