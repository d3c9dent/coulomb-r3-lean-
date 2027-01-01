import CoulombR12.Centres.Model

/-! The pivot floor costs at most one normalized mass. The other occurrences are charged to the nearest cell centre. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Repetition
variable {V E : Type} {J : ℕ} {s N C L : ℝ}
namespace Model

def extra (a : Model J) (k : ℝ → ℝ≥0∞) (s : ℝ) :=
  ∫⁻ t in Icc 0 s, ENNReal.ofReal (a.fee t) * k t

def keep (a : Model J) (k : ℝ → ℝ≥0∞) (I : Set ℝ) :=
  ∫⁻ t in I, ENNReal.ofReal (a.factor^J) * k t

variable [NeZero J] {k : ℝ → ℝ≥0∞}

lemma extra_eq (a : Sym2 V → Model J) (k : Sym2 V → ℝ → ℝ≥0∞) (s) (e) :
    extraMoment k (cells a) s e = (a e).extra (k e) s := rfl

lemma keep_eq (a : Sym2 V → Model J) (k : Sym2 V → ℝ → ℝ≥0∞) (I : Set ℝ) (e) :
    (∫⁻ t in I, adjusted (cells a) k e t) = (a e).keep (k e) I := rfl

omit [NeZero J] in
lemma keep_single (z : ℝ) (I : Set ℝ) :
    (single J z).keep k I = (∫⁻ t in I, k t) := by simp [keep,single]

lemma extra_single (z s : ℝ) :
    (single J z).extra k s = (∫⁻ t in Icc 0 s, ENNReal.ofReal |t-z| * k t) := by
  simp only [extra,single_fee]

variable {a : Model J}

omit [NeZero J] in
lemma keep_bound (mass : (∫⁻ t in Icc 0 s, k t) ≤ ENNReal.ofReal (C * a.factor)) :
    a.keep k (Icc 0 s) ≤ ENNReal.ofReal (C * a.factor^(J+1)) := by
  have p := zero_le_one.trans a.floor
  unfold keep
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right mass _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg p _),pow_succ]
  ring_nf

lemma extra_bound (h : a.pivot = 0) (short : s ≤ 1)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (mk : Measurable k)
    (mass : (∫⁻ t in Icc 0 s, k t) ≤ ENNReal.ofReal (C * a.factor))
    (moment : (∫⁻ t in Icc 0 s, ENNReal.ofReal (a.closest t) * k t) ≤ ENNReal.ofReal L) :
    a.extra k s ≤ ENNReal.ofReal (L + C) := by
  have pos := zero_lt_one.trans_le a.floor
  unfold extra
  calc
    _ ≤ ∫⁻ t in Icc 0 s,
          ENNReal.ofReal (a.closest t) * k t + ENNReal.ofReal (1 / a.factor) * k t := by
      refine setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
      rw [← add_mul]
      apply mul_le_mul_left
      rw [← ENNReal.ofReal_add (a.nn t) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold fee
      rw [h,sub_zero,abs_of_nonneg ht.1]
      exact max_le (le_add_of_nonneg_right (by positivity))
        ((div_le_div_of_nonneg_right (ht.2.trans short) pos.le).trans
          (le_add_of_nonneg_left (a.nn t)))
    _ ≤ ENNReal.ofReal L + ENNReal.ofReal C := by
      rw [lintegral_add_left (f := fun t => ENNReal.ofReal (a.closest t) * k t) (a.meas.ennreal_ofReal.mul mk),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine add_le_add moment ((mul_le_mul_right mass _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity),show 1/a.factor * (C*a.factor) = C by field_simp]
    _ = _ := (ENNReal.ofReal_add hl hc).symm

end Model

end
end CoulombR12.Centres
