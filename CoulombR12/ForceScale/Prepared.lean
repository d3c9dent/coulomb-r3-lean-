import CoulombR12.ForceScale.Power
import CoulombR12.ForceScale.Short
import CoulombR12.ForceScale.Rounding
import CoulombR12.ForceScale.Count
import CoulombR12.ForceDetails.Cost

/-! The threshold may depend on F. The constant in the comparison and the leading coefficient in the impulse bound do not. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceScale
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}
open ForceSecant

def constant (B : VlasovBackground) (β C D : ℝ) :=
  cost B β C D + (D+1)*D + (1+1)

theorem constant_pos (B : VlasovBackground) (β C : ℝ) (dp : 0 < D) :
    0 < constant B β C D := by
  have p := bulkTraceConst_pos B β
  unfold constant cost
  positivity

/-- Conditions on the number of particles alone. C controls the arm sum, D is
the probe constant, and F is the candidate coefficient for the primitive. -/
structure Prepared (B : VlasovBackground) (β γ C D F : ℝ) (n : ℕ) : Prop where
  size : 3 ≤ n
  log : 2 ≤ probeLog n
  scale : 1 / probeH n + Real.log 2 ≤ γ * probeLog n
  small : F * probeLog n * Real.sqrt (probeH n) * bulkRho n γ 1 ≤ (n:ℝ)^(-(1/3:ℝ))
  probe : F * Real.sqrt (probeH n) ≤ probeLog n
  shift : coefficient B F n ≤ 1
  ratio_small : ratio B β / probeLog n ≤ 1/4
  first : 12 * coefficient B F n * D ≤ 1
  card : ∀ R : ℝ, (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R →
      (2*(bulkK0 β:ℝ)+1) + (bulkK0 β:ℝ)*Real.exp (2*C)*probeLog n^5 ≤ n*R^2*probeH n
  strong : ∀ R : ℝ, (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R →
      bulkTraceConst B β * Real.sqrt (probeLog n / n) *
        (Real.exp (2*C)*probeLog n * (n:ℝ)^(β/2)) ≤ R * probeLog n * Real.sqrt (probeH n)
  second : ∀ R : ℝ, (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R →
      96 * charge B β C n ≤ R * probeLog n * Real.sqrt (probeH n)
  finish : ∀ R : ℝ, R ≤ (n:ℝ)^(-(1/2:ℝ)+2*γ) →
      constant B β C D * R * probeLog n * Real.sqrt (probeH n) ≤ probeH n

theorem prepare (B : VlasovBackground) {F : ℝ}
    (bp : 0 < β) (bg : β < γ) (gp : γ < 1/20)
    (cp : 0 ≤ C) (dp : 0 < D) (fp : 0 < F) :
    ∀ᶠ n : ℕ in atTop, Prepared B β γ C D F n := by
  have g := bp.trans bg
  have c := constant_pos B β C dp
  have small := vanishing B F
  have d := (small.const_mul 12).mul_const D
  rw [mul_zero,zero_mul] at d
  filter_upwards [large,rounding g,Detail.bulk_remainder_small fp gp,
    logs.eventually (eventually_ge_atTop F),logs.eventually (eventually_ge_atTop (4*ratio B β)),
    small.eventually (gt_mem_nhds zero_lt_one),d.eventually (gt_mem_nhds zero_lt_one),
    count β γ C g,trace_price B β γ C bp bg cp,
    negligible B β C γ bp g (by norm_num : (0:ℝ) < 1/96),short γ _ gp c.le]
    with n ⟨ns,l⟩ sc sm k r t u card tr y a
  refine ⟨ns,l,sc,sm,?_,le_of_lt t,?_,le_of_lt u,card,tr,?_,a⟩
  · exact (mul_le_of_le_one_right fp.le (window (by linarith : 1 ≤ probeLog n)).2.1).trans k
  · rw [div_le_iff₀ (by linarith : 0 < probeLog n)]
    linarith
  · exact fun R low => by linarith [y R low]

end
end CoulombR12.ForceScale
