import CoulombR12.Branch.Endpoints
import CoulombR12.Branch.Coordinates

/-! Sum the bad and regular contributions at tolerance p using the cut-off p^(1/100). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Branch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a b T s t x₀ C M A q N R D r δ η p c d : ℝ} {B : RoughSpatialField} {P : Density T}
    {Q : Set PhasePoint} {x v w z : R3}

    {k : RoughActualCut B (-a) T} {S : Set PhasePoint} {E : Set (ℝ × PhasePoint)}
    {K c₀ : ℝ≥0∞}

def rise (B : RoughSpatialField) (a T D R : ℝ) (K : ℝ≥0∞) :=
  K + ENNReal.ofReal (factor B a T R)*ENNReal.ofReal (price T D)*elapsed a T

lemma rise_fin (B : RoughSpatialField) (a T D R : ℝ) (f : K < ⊤) : rise B a T D R K < ⊤ := by
  unfold rise elapsed
  finiteness

lemma exponent (rp : 0 < r) (ru : r ≤ 1) :
    ENNReal.ofReal ((r^8)⁻¹) * ENNReal.ofReal ((r^100)^2) ≤ ENNReal.ofReal r := by
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (r^8)⁻¹ * (r^100)^2 = r^192 by field_simp]
  simpa using pow_le_pow_of_le_one rp.le ru (show 1 ≤ (192:ℕ) by decide)

theorem factor_nn (reg : Tree.Regular B a T) (rn : 0 ≤ R) : 0 ≤ factor B a T R := by
  have := sub_nonneg.mpr (reg.origin.1.trans reg.origin.2)
  have := B.remainder_nonneg
  unfold factor
  dsimp only
  positivity

theorem power (reg : Tree.Regular B a T) (j : 0 < R) (g : Small B a T R K)
    (m : MeasurableSet E) (u : ∀ z ∈ E, z.1 ∈ Icc (-a) T ∧ ‖z.2.1‖ ≤ R)
    (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (h : ∀ t (ht : t ∈ Icc (-a) T), ∃ F : End T D, ∀ z, (t,z) ∈ E → k.cut ht z ∈ F.ok p) :
    ((times a T).prod (velocities R)) E ≤ rise B a T D R K * ENNReal.ofReal (p^(0.01:ℝ)) := by
  obtain ⟨rp,ru,e⟩ := Fork.root pp pu
  refine (frozen reg j g rp ru m u dn pp pu h).trans ?_
  rw [rise,add_mul,ENNReal.ofReal_mul (factor_nn reg j.le),
    ENNReal.ofReal_mul (price_nn reg.origin.2 dn)]
  refine add_le_add le_rfl ?_
  have w := exponent rp ru
  rw [e] at w
  refine le_trans (b:=ENNReal.ofReal (factor B a T R)*ENNReal.ofReal (price T D)*elapsed a T*
    (ENNReal.ofReal (((p^(0.01:ℝ))^8)⁻¹) * ENNReal.ofReal (p^2))) ?_
    (mul_le_mul_right w _)
  exact le_of_eq (by ac_rfl)


end
end CoulombR12.Branch
