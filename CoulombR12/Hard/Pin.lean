import CoulombR12.Passages.Profile
import CoulombR3.Section2.HardPredictScales

/-! A hard pin need not be chosen at the minimum. Work directly around
the pin. The short inequality uses whichever endpoint has smaller
radius. For remote dates use the definition of the two-date peak. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Profile
variable {k : ℕ} {S : GroupSystem k} {i j : Fin k} (F : Profile S i j)


theorem pin_one {a C₇ : ℝ} (ha : a ∈ Icc 0 S.t₁) (hpin : S.r i j a ≤ C₇ * F.p) :
    1 ≤ C₇ := by
  apply (mul_le_mul_iff_left₀ F.p_pos).mp
  rw [one_mul]
  exact (F.minimum a ha).trans hpin

theorem radial_profile_at_pin {a C₇ : ℝ} (ha : a ∈ Icc 0 S.t₁)
    (hpin : S.r i j a ≤ C₇ * F.p) (t : ℝ) (ht : t ∈ Icc 0 S.t₁) (d : |t-a| ≤ F.lag) :
    let B := 1 + C₇ / F.c
    F.c / B * (F.p + F.Q * |t-a|) ≤ S.r i j t ∧
      S.r i j t ≤ F.C * B * (F.p + F.Q * |t-a|) := by
  dsimp only
  have hC₇ := F.pin_one ha hpin
  have c := F.hc
  have p := F.p_pos
  have q := F.hQ
  have k := zero_lt_one.trans_le hC₇
  let B := 1+C₇/F.c
  have b : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have bp := zero_lt_one.trans_le b
  have m := F.minimum _ ht
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ bp]
    rcases le_total (S.r i j a) (S.r i j t) with h|h
    · exact (mul_le_mul_of_nonneg_left (add_le_add (F.minimum a ha) le_rfl) c.le).trans
        ((F.law.low a ha t ht d h).trans (le_mul_of_one_le_right (F.hsep t ht).le b))
    · have e := F.law.low t ht a ha ((abs_sub_comm a t).trans_le d) h
      rw [abs_sub_comm a t] at e
      have r : C₇ ≤ C₇ / F.c := (le_div_iff₀ c).mpr (mul_le_of_le_one_right k.le F.law.cu)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right m bp.le)
      unfold B
      linarith only [e,hpin,mul_le_mul_of_nonneg_left m c.le,
        mul_le_mul_of_nonneg_right r p.le,p.le]
  · have j : C₇ ≤ B := (show C₇ ≤ C₇/F.c from
      (le_div_iff₀ c).mpr (mul_le_of_le_one_right k.le F.law.cu)).trans
        (le_add_of_nonneg_left zero_le_one)
    refine (F.spread a ha t ht).trans ?_
    rw [mul_assoc,mul_add B]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (hpin.trans (mul_le_mul_of_nonneg_right j p.le))
      (le_mul_of_one_le_left (by positivity) b)) F.hC.le

theorem remote_height {a C₇ t : ℝ} (ha : a ∈ Icc 0 S.t₁) (hpin : S.r i j a ≤ C₇ * F.p)
    (ss : F.ss ≤ 1) (ht : t ∈ Icc 0 S.t₁) (d : F.lag ≤ |t-a|) :
    height S.N F.Q (S.r i j) t ≤ C₇ ^ 2 := by
  have g := F.pin_one ha hpin
  have n := S.hN
  have q := F.hQ
  have u := F.hsep a ha
  have v := F.hsep t ht
  rcases min_le_iff.mp ((F.law.pair ht ha d).trans ss) with l|l
  · exact l.trans (one_le_pow₀ g)
  · have r := hpin.trans (mul_le_mul_of_nonneg_left (F.minimum t ht) (by linarith))
    unfold height at *
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at l ⊢
    rw [one_mul] at l
    exact l.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le r 2) n.le) q.le).trans_eq (by ring))

end Profile
end Passages
end
end CoulombR12
