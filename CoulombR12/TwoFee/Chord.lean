import CoulombR12.TwoFee.Bridge

/-! Each normalized chord costs N^(-1+12μ+4α), including the full radius enlargement. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoFee
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open TreeVolume Restoration PinMoment
open TwoChords
open TwoChords.Residence (base thick)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n : ℕ} {N c R a T A H s t r u x p q P Q d E μ M α δ : ℝ}
    {z y : PhasePoint} {b j : RoughPin} {w C W : ℝ≥0∞}

def lifted (N μ p : ℝ) := max p (thick μ N)

/-- Density in the original time variable, divided by the actual edge mass M. -/
def normalized (N T a A s M : ℝ) (t : ℝ) (z : PhasePoint) :=
  ENNReal.ofReal (M⁻¹*N⁻¹) * rate N a (blockLen T N) A s (t,z)

lemma absorb (h : N^(-(4*α)) ≤ M) (pn : 0 < N) :
    ENNReal.ofReal (M⁻¹*N⁻¹) * ENNReal.ofReal (N^(12*μ)) ≤ charge N μ α := by
  have m := (Real.rpow_pos_of_pos pn _).trans_le h
  have u := inv_anti₀ (by positivity) h
  rw [Real.rpow_neg pn.le,inv_inv] at u
  rw [charge,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u
    (by positivity : 0 ≤ N⁻¹)) (by positivity : 0 ≤ N^(12*μ))).trans_eq ?_
  rw [Real.rpow_add pn,Real.rpow_add pn,Real.rpow_neg_one]
  ring

lemma widen (np : 1 ≤ N) (mp : 0 ≤ μ) (l : base μ N ≤ p) (qp : 0 < q) :
    unit p q ≤ ENNReal.ofReal (N^(12*μ))*unit (lifted N μ p) q := by
  have pn := zero_lt_one.trans_le np
  have pp : 0 < p := (Real.rpow_pos_of_pos pn _).trans_le l
  rw [unit,unit,lifted,←ENNReal.ofReal_mul (by positivity),←div_eq_mul_inv,←one_div]
  exact ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using (Paper.wide_price pp qp zero_le_one np mp l))

theorem chord (l : Spread.Sample N c R T a A) (v : Bin N z p q)
    (m : z ∈ FreePin.phase N c R) (s₀ : s ≤ T) (nz : normalized N T a A s M t z ≠ 0)
    (e : R+4 ≤ E) (h : N^(-(4*α)) ≤ M) (mp : 0 ≤ μ) (lo : base μ N ≤ p) :
    Test E p q (castPin t z) ∧ normalized N T a A s M t z ≤
      charge N μ α * fee N T a A R * unit (lifted N μ p) q := by
  have n : rate N a (blockLen T N) A s (t,z) ≠ 0 :=
    fun j => nz (by rw [normalized,j,mul_zero])
  obtain ⟨d,g⟩ := sampled l v e m s₀ n
  have qp : 0 < q := ((Real.rpow_pos_of_pos l.pn _).trans_le
    (l.actual m n s₀).2.low).trans_le v.q₁
  refine ⟨d,?_⟩
  apply le_trans (mul_le_mul' le_rfl (g.trans (mul_le_mul' le_rfl (widen l.one mp lo qp))))
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' (absorb h l.pn) le_rfl) le_rfl)
  exact le_of_eq (by ac_rfl)

lemma square (pn : 0 < N) : (charge N μ α)^2 =
    ENNReal.ofReal (N^(-2+24*μ+8*α)) := by
  rw [charge,←ENNReal.ofReal_pow (by positivity),←Real.rpow_mul_natCast pn.le]
  congr 2
  push_cast
  ring

end
end CoulombR12.TwoFee
