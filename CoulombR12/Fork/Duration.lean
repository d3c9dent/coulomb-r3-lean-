import CoulombR12.Fork.Track

/-! The time within distance p and with relative speed at least r is bounded by a constant times p / r². The partition is in total variation. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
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

variable {A : ℝ → ℝ} {L V : ℝ → R3}

def run (T D : ℝ) (V : ℝ → R3) (A : ℝ → ℝ) :=
  ∀ a ∈ Icc 0 T, A a ∈ Icc 0 D ∧
    ∀ b ∈ Icc 0 T, a ≤ b → dist (V b) (V a) ≤ A b - A a

def visit (T p r : ℝ) (L V : ℝ → R3) :=
  {s | s ∈ Icc 0 T ∧ ‖L s‖ ≤ p ∧ r ≤ ‖V s‖}

lemma diameter (j : run T D V A) (cn : Continuous V)
    (eq : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, L b - L a = ∫ t in a..b, V t)
    (rp : 0 < r) (i : a ∈ visit T p r L V) (k : b ∈ visit T p r L V)
    (ab : a ≤ b) (g : A b - A a ≤ r/2) :
    |b-a| ≤ 4*p/r := by
  have e : ‖L b - L a - (b-a) • V a‖ ≤ r/2 * |b-a| := by
    rw [eq a i.1 b k.1,←intervalIntegral.integral_const,
      ←intervalIntegral.integral_sub (cn.intervalIntegrable _ _) intervalIntegrable_const]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have t := uIoc_subset_uIcc hu
    have m := uIcc_subset_Icc i.1 k.1 t
    rw [uIcc_of_le ab] at t
    have w := (j u m).2 b k.1 t.2
    rw [← dist_eq_norm]
    exact ((j a i.1).2 u m t.1).trans (by linarith [dist_nonneg (x:=V b) (y:=V u)])
  have h := norm_sub_norm_le ((b-a) • V a) (L b-L a)
  rw [norm_sub_rev ((b-a) • V a),norm_smul,Real.norm_eq_abs] at h
  rw [le_div_iff₀ rp]
  linarith [norm_sub_le (L b) (L a),i.2.1,k.2.1,mul_le_mul_of_nonneg_left i.2.2 (abs_nonneg (b-a))]

def dwell (D : ℝ) := 16*(2*D+1)

open Exceptional.Rank in
theorem duration (j : run T D V A) (cn : Continuous V)
    (eq : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, L b - L a = ∫ t in a..b, V t)
    (dn : 0 ≤ D) (pn : 0 ≤ p) (rp : 0 < r) (ru : r ≤ 1) :
    volume (visit T p r L V) ≤ ENNReal.ofReal (dwell D * p / r^2) := by
  let I := visit T p r L V
  let F := grid D (r/2)
  let B (i : ℕ) := {a ∈ I | cell D (r/2) (A a) = i}
  have h {s} (v : s ∈ I) : |A s| ≤ D := by
    have m := (j s v.1).1
    rw [abs_of_nonneg m.1]; exact m.2
  have sub : I ⊆ ⋃ i ∈ F, B i := fun a t =>
    mem_iUnion₂.mpr ⟨_,cell_mem (h t) (half_pos rp),t,rfl⟩
  have e (i : ℕ) : volume (B i) ≤ ENNReal.ofReal (2*(4*p/r)) := by
    have m : volume (B i) ≠ ⊤ ∧ volume.real (B i) ≤ 2*(4*p/r) := by
      apply line_volume (by positivity)
      rintro s ⟨a,q⟩ t ⟨b,w⟩
      have f := cell_dist (h a) (h b) (half_pos rp) (q.trans w.symm)
      rcases le_total s t with l|l
      · exact diameter j cn eq rp a b l ((le_abs_self _).trans f)
      rw [abs_sub_comm] at f ⊢
      exact diameter j cn eq rp b a l ((le_abs_self _).trans f)
    exact (ofReal_measureReal m.1).ge.trans (ENNReal.ofReal_le_ofReal m.2)
  refine (measure_mono sub).trans ((measure_biUnion_finset_le F B).trans
    ((Finset.sum_le_sum fun i _ => e i).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (card_grid dn (half_pos rp) (by linarith))
    (by positivity)).trans_eq ?_
  unfold dwell
  ring

end
end CoulombR12.Fork
