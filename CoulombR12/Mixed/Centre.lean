import CoulombR12.Mixed.Quadratic

/-! The local one-centre inequality, with both impulses restricted to the
integration set. The stopping times of the two prefixes may differ. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}

variable (hn : 0 < N) (hk : 0 ≤ K) (R : Regular s r) (G : Regular u q)
    (meas : MeasurableSet J) (h : J ⊆ Icc 0 s) (h' : J ⊆ Icc 0 u)

include hn R G h h'

theorem moment_int (K τ : ℝ) :
    IntegrableOn (fun t => |t-τ| * secantKernel K N (r t) (q t)) J := by
  have a : Icc 0 (min s u) ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_left ..)
  have b : Icc 0 (min s u) ⊆ Icc 0 u := Icc_subset_Icc_right (min_le_right ..)
  have U : Regular (min s u) r := ⟨R.cont.mono a,fun t ht => R.pos t (a ht)⟩
  have V : Regular (min s u) q := ⟨G.cont.mono b,fun t ht => G.pos t (b ht)⟩
  exact (((continuousOn_id.sub (continuousOn_const (c := τ))).abs.mul
    (Repeat.continuous hn U V K)).integrableOn_compact isCompact_Icc).mono_set
    fun t ht => ⟨(h ht).1,le_min (h ht).2 (h' ht).2⟩

include hk meas

theorem centred (τ : ℝ) :
    (⨅ z, onSet K N r q J z) ≤ onSet K N r q J τ := by
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨z,rfl⟩
  apply setIntegral_nonneg meas
  intro t ht
  unfold secantKernel
  positivity [R.pos t (h ht),G.pos t (h' ht)]

theorem local_one (hc : 0 < c) (hq : 0 < Q)
    (rad : ∀ t ∈ J, c * Q * |t-τ| ≤ r t) :
    onSet K N r q J τ ≤ K/c * (Real.sqrt (kick N r J * kick N q J) + kick N q J) / Q := by
  have H := product_int hn R G h h'
  have L := integrable hn G h' 2
  calc
    _ ≤ K/(c*Q) * (∫ t in J, ((N*r t*q t)⁻¹ + (N*q t^2)⁻¹)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (moment_int hn R G h h' _ _)
        ((H.add L).const_mul _) meas (fun t ht => ?_)
      have hr := R.pos t (h ht)
      have hh := G.pos t (h' ht)
      have l := (le_div_iff₀' (mul_pos hc hq)).mpr (rad t ht)
      refine (mul_le_mul_of_nonneg_right l
        (show 0 ≤ secantKernel K N (r t) (q t) by unfold secantKernel; positivity)).trans_eq ?_
      unfold secantKernel
      field_simp
    _ ≤ K/(c*Q) * (Real.sqrt (kick N r J * kick N q J) + kick N q J) := by
      rw [integral_add H L]
      exact mul_le_mul_of_nonneg_left (add_le_add (schwarz hn R G meas h h') le_rfl)
        (by positivity)
    _ = _ := by ring

theorem one (hc : 0 < c) (hq : 0 < Q)
    (rad : ∀ t ∈ J, c * Q * |t-τ| ≤ r t) :
    onSet K N r q J τ ≤ K/c * (Real.sqrt (impulse N s r * impulse N u q) + impulse N u q) / Q := by
  have i := kick_le hn R h
  have j := kick_le hn G h'
  have := kick_nonneg hn r J
  have := kick_nonneg hn q J
  have := impulse_nn hn R
  have := impulse_nn hn G
  refine (local_one hn hk R G meas h h' hc hq rad).trans ?_
  gcongr
end Passages.Mixed
end
end CoulombR12
