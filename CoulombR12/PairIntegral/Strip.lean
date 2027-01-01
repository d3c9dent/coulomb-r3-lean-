import CoulombR12.PairIntegral.Restrict
import CoulombR12.FreeLaunch.Admit

/-! The negative date and any strip of the same cost can be paid before testing a launch. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}

variable (F : FlowData a T) (i j : Bin n C)

open LaunchPrice (gap cut fine)

lemma strip_price (n₁ : 1 ≤ (n:ℝ)) (cp : 1 ≤ C) (fi : fine i)
    (m : MeasurableSet I) (sub : I ⊆ Icc (-a) T)
    (kn : 0 ≤ R) (h : volume I ≤ ENNReal.ofReal (R*(cut n)^2)) (x z : PhasePoint) :
    cost (Icc (-a) T) (strip I (raw F i j x z)) ≤
      ENNReal.ofReal (FreeDwell.constant F C*R*LaunchPrice.pay n) := by
  rw [strip_cost m (raw_m ..) sub]
  simp_rw [integrate]
  exact LaunchPrice.on_strip F i j x z n₁ cp fi sub kn h

def early (a T : ℝ) := Icc (-a) T ∩ Icc (-(C*(i.p/i.q))) 0

lemma early_m (a T : ℝ) : MeasurableSet (early i a T) :=
  measurableSet_Icc.inter measurableSet_Icc

lemma in_early (h : FreeLaunch.date (a:=a) (T:=T) i s) (g : s < 0) :
    s ∈ early i a T := by
  have e := h.2.resolve_left (not_le.mpr g)
  exact ⟨h.1,(abs_le.mp e).1,g.le⟩

lemma early_price (n₁ : 1 ≤ (n:ℝ)) (cp : 1 ≤ C) (fi : fine i) (x z : PhasePoint) :
    cost (Icc (-a) T) (strip (early i a T) (raw F i j x z)) ≤
      ENNReal.ofReal (FreeDwell.constant F C*C*LaunchPrice.pay n) := by
  have c := (zero_lt_one.trans_le cp).le
  refine strip_price F i j n₁ cp fi (early_m ..) inter_subset_left c
    ((measure_mono inter_subset_right).trans ?_) x z
  rw [Real.volume_Icc,zero_sub,neg_neg]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (LaunchPrice.negative i n₁ fi) c)

lemma early_borel (x z : PhasePoint) : Borel (strip (early i a T) (raw F i j x z)) :=
  strip_m (early_m ..) (raw_m ..)

lemma too_close (n₁ : 1 ≤ N) :
    gap N / N^(-(1/3:ℝ)) ≤ (cut N)^2 ∧ gap N ≤ (cut N)^2 := by
  have p := zero_lt_one.trans_le n₁
  rw [gap,cut,←Real.rpow_mul_natCast p.le,←Real.rpow_sub p]
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le n₁ <;> norm_num [Initial.ud]

end
end CoulombR12.PairIntegral
