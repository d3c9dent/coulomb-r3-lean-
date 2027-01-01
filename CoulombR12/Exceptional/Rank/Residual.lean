import CoulombR12.Exceptional.Rank.Mixed

/-! Piecewise unforced comparison of a target, with no derivative
required of its error. -/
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

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
variable {Y : Piece}

def residual (P : Density T) (Y : Piece) (t : ℝ) := Y.2 t - (P.move 0 t Y.1).1

structure Approx (P : Density T) (D p : ℝ) (Y : Piece) (I : Set ℝ) : Prop where
  bounds : Y ∈ pieces D
  near : ∀ t ∈ I, dist (Y.2 t) (P.move 0 t Y.1).1 ≤ D*p^(0.45:ℝ)
  error : ∀ s ∈ I, ∀ t ∈ I, ‖residual P Y t - residual P Y s‖ ≤ D*p^(0.45:ℝ)*|t-s|

namespace Rank
variable {M : ℝ}

def comparable (P : Density T) (R D : ℝ) := mixCost P (2*R+1) + P.M + D + 2

lemma comparable_nn (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D) :
    0 ≤ comparable P R D := by
  have := mix_nn P tn (by positivity : 0 ≤ 2*R+1)
  have := P.m_nonneg
  unfold comparable
  positivity

lemma cost_le {x y A B : ℝ} (an : 0 ≤ A) (bn : 0 ≤ B) (dn : 0 ≤ D)
    (pp : 0 < p) (xn : 0 ≤ x) (yn : 0 ≤ y) (u : A+B+D+2 ≤ M) :
    (p+p) + D*p^(0.45:ℝ)*x + (A*(x+y)^2 + B*x^2) ≤ remainder M p x y := by
  have m : 0 ≤ M := by linarith
  have e := mul_le_mul_of_nonneg_right (show D ≤ M by linarith) (by positivity : 0 ≤ p^(0.45:ℝ)*x)
  have a := mul_le_mul_of_nonneg_right (show A+B ≤ M by linarith) (sq_nonneg (x+y))
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xn (le_add_of_nonneg_right yn) 2) bn
  have c := mul_le_mul_of_nonneg_right (show 2 ≤ M by linarith) pp.le
  unfold remainder
  linarith only [e,a,b,c,show 0 ≤ M*p^(0.45:ℝ)*y by positivity]

lemma cancel {x x' v v' z z' h h' y : R3} :
    ‖v-v'+y‖ ≤ (‖x-z‖+‖x'-z'‖) + ‖(z-h)-(z'-h')‖ +
      (‖x-x'-(v+y)‖ + ‖h-h'-v'‖) := by
  rw [add_comm ‖x-x'-(v+y)‖]
  conv_lhs => rw [show v-v'+y = ((x-z) - (x'-z') + ((z-h)-(z'-h'))) +
      ((h-h'-v') - (x-x'-(v+y))) by abel]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)) (norm_sub_le ..))

theorem hit_taylor (dn : 0 ≤ D) (pp : 0 < p) (hY : Approx P D p Y I)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hs : s ∈ Icc 0 T ∩ I) (ht : t ∈ Icc 0 T ∩ I)
    {h : PhasePoint} (hh : ‖h‖ ≤ 2*R+1) (hm : comparable P R D ≤ M)
    (e : dist (P.move b a z') (z + r • h) ≤ drift P (2*R+1) * |r|^2)
    (i : dist (P.move a s z).1 (Y.2 s) ≤ p) (j : dist (P.move b t z').1 (Y.2 t) ≤ p) :
    ‖(t-s) • ((P.move a s z).2-(P.move 0 s Y.1).2) + r • dPos P a s z h‖ ≤
      remainder M p |t-s| |r| := by
  have tn := ha.1.trans ha.2
  have h₀ := left_mem_Icc.mpr tn
  have y := pos_time_taylor P h₀ hs.1 ht.1 Y.1
  have x := space_time_taylor P ha hb hs.1 ht.1 hh e
  have q := hY.error s hs.2 t ht.2
  rw [dist_eq_norm] at i j
  rw [smul_sub]
  refine cancel.trans ((add_le_add (add_le_add (add_le_add j i) q) (add_le_add x y)).trans ?_)
  exact cost_le (mix_nn P tn ((norm_nonneg _).trans hh)) P.m_nonneg dn pp
    (abs_nonneg _) (abs_nonneg _) hm

end Rank
end Exceptional
end
end CoulombR12
