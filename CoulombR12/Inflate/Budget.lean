import CoulombR12.Inflate.Reference
import CoulombR3.Section3.MomentBudget

/-! The complete integral is smaller than any fixed positive multiple of the reciprocal stamp count. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}

def cost (N D T a ζ K C : ℝ) :=
  D*Real.log N^3 * (estimate N ζ K C * (T+a))

theorem room (zp : 0 < ζ) (dp : 0 ≤ D) (tp : 0 ≤ T) (ap : 0 ≤ a)
    (xp : 1 ≤ L) (K C : ℝ) :
    ∀ᶠ N : ℝ in atTop, cost N D T a ζ K C ≤ 1/(L*blockCount N) := by
  have p := coeff_nn K C
  have s := sub_pos.mpr decays.2
  have l := zero_le_one.trans xp
  let U := 4*D*(T+a)*L*coefficient K C
  let V := U*2^(5/4:ℝ)*(1-decay)⁻¹
  have up : 0 ≤ U := by unfold U; positivity
  have vp : 0 ≤ V := by unfold V; positivity
  filter_upwards [eventually_ge_atTop (3:ℝ),
    PinMoment.log_budget (show -(3/140:ℝ) < 0 by norm_num) up 4,
    PinMoment.log_budget (show -(3*ζ/16) < 0 by linarith) vp 4] with N hn i j
  rw [Real.rpow_zero] at i j
  have z := (one_lt_log_of_three_le hn).le
  have b : (blockCount N:ℝ) ≤ 2*Real.log N := by
    unfold blockCount; linarith [Nat.ceil_lt_add_one (zero_le_one.trans z)]
  have m := blockCount_pos hn
  have c : 0 < N := by linarith
  have nn := nonnegative c ζ K C
  have pos : 0 ≤ cost N D T a ζ K C := by unfold cost; positivity [zero_lt_one.trans_le z]
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b l) pos).trans ?_
  unfold V at j
  unfold U at i j
  unfold cost estimate gain
  linarith only [i,j]

def price (N L : ℝ) := ENNReal.ofReal (1/(L*blockCount N))

lemma price_le (hn : 3 ≤ N) (xp : 1 ≤ L) : price N L ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le xp
    (by exact_mod_cast one_le_blockCount hn)))

theorem fixed (hp : 0 < N) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R)
    (dp : 0 ≤ D) (ln : 1 ≤ Real.log N)
    {g : RoughPin → ℝ} (m : Measurable g) (h : Sections a T K g)
    {ν : Measure R3} [IsProbabilityMeasure ν]
    (dom : μ ≤ ENNReal.ofReal (D*Real.log N^3) • FreePin.ref a T R ν)
    (pay : cost N D T a ζ K C ≤ 1/(L*blockCount N)) :
    (∫⁻ p, major N ζ C (g p) ∂μ) ≤ price N L := by
  refine (single hp kp cp rp m h ζ dom).trans ?_
  rw [←ENNReal.ofReal_mul (nonnegative hp ζ K C),
    ←ENNReal.ofReal_mul (by positivity [zero_lt_one.trans_le ln])]
  exact ENNReal.ofReal_le_ofReal pay

end
end CoulombR12.Inflate
