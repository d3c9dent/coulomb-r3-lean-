import CoulombR12.TwoSpread.Upper
import CoulombR12.TwoIntegral.Theorem
import CoulombR3.Section3.MarkedExpand

/-! Local costs at fixed dyadic scales in eq:twofactor. -/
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

def unit (p q : ℝ) := ENNReal.ofReal ((p^3*q)⁻¹)

def fee (N T a A R : ℝ) : ℝ≥0∞ := ENNReal.ofReal (16 * Spread.fee N T a A R)

def charge (N μ α : ℝ) := ENNReal.ofReal (N^(-1+12*μ+4*α))

structure Bin (N : ℝ) (z : PhasePoint) (p q : ℝ) : Prop where
  p₁ : ‖z.1‖ ≤ p
  p₂ : p ≤ 2*‖z.1‖
  q₁ : TreeVolume.scale N z ≤ q
  q₂ : q ≤ 2*TreeVolume.scale N z

def Test (E p q : ℝ) (y : PhasePoint) :=
  ‖y.1‖ ≤ E*p ∧ ‖y.2‖ ≤ E*q

lemma Test.sign (f : Test E p q y) (m : z = y ∨ z = -y) : Test E p q z := by
  rcases m with rfl|rfl
  · exact f
  simpa only [Test,Prod.fst_neg,Prod.snd_neg,norm_neg] using f

lemma Test.weaken (a : Test E p q z) (e : E ≤ H) (h : 0 ≤ E) (up : p ≤ P)
    (pp : 0 ≤ p) (qp : 0 ≤ q) : Test H P q z :=
  ⟨a.1.trans (mul_le_mul e up pp (h.trans e)),a.2.trans (mul_le_mul_of_nonneg_right e qp)⟩

lemma scale_up (hp : 0 < r) (hq : 0 < u) (pp : 0 < p) (pq : 0 < q)
    (pr : p ≤ 2*r) (qu : q ≤ 2*u) (hn : 0 ≤ H) :
    ENNReal.ofReal (H/(r^3*u)) ≤ ENNReal.ofReal (16*H)*unit p q := by
  rw [unit,←ENNReal.ofReal_mul (by positivity),←div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ H*((2*r)^3*(2*u)) := by gcongr
    _ = _ := by ring

lemma fee_one (l : Spread.Sample N c R T a A) : 1 ≤ fee N T a A R :=
  ENNReal.one_le_ofReal.mpr (by linarith [l.paid])

lemma fee_fin (N T a A R : ℝ) : fee N T a A R ≠ ⊤ := ENNReal.ofReal_ne_top

end
end CoulombR12.TwoFee
