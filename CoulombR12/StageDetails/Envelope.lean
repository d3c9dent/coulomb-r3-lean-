import CoulombR12.StageDetails.Limits

/-! Uniform scalar-row bounds at the actual widths and rates, allowing any positive logarithmic tolerance. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StageDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Coordinates Passages
open PinMoment (log_budget)
variable {n i j r : ℕ} {w : Coordinates.Range} {B : VlasovBackground}
    {N A a b α σ δ ε η K C g X P E M : ℝ} {p : LocalTestParams}

def Paid (N A a b σ δ : ℝ) : Prop :=
  ∀ X : ℝ, 1 ≤ X → X ≤ N^(a/100) →
    let K := 4*A*Real.log N*N^b
    let P := 6*(2*(9*X)*K)
    let η := 9*(6*(8*(9*X)*(2*K*N^(-σ))))
    X*η ≤ 1/2 ∧ 2*X*(1+P) ≤ N^(2*b) ∧ 2*X*(1+P)*η ≤ δ

theorem scaled (ha : 0 < a) (hb : a < b) (bs : b ≤ σ/2000)
    (hn : 0 ≤ A) (dp : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, Paid N A a b σ δ := by
  have mp : 0 < min (1/2:ℝ) (δ/2) := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),ordinary ha hb bs
    (show 0 ≤ 432*A by positivity) (show 0 ≤ 31104*A by positivity) mp] with N h u
  intro X ox xb K P η
  have hx := zero_le_one.trans ox
  have np := one_pos.trans h
  have lp := Real.log_pos h
  have pn : 0 ≤ P := by unfold P K; positivity
  have en : 0 ≤ η := by unfold η K; positivity
  have z := u X P η xb pn en (le_of_eq (by unfold P K;ring)) (le_of_eq (by unfold η K;ring))
  refine ⟨?_,z.2,?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hx (le_add_of_nonneg_right pn)) en).trans
      (le_min_iff.mp z.1).1
  linarith only [(le_min_iff.mp z.1).2]

theorem paid (w : Coordinates.Range) (r i : ℕ) (ha : 0 ≤ A) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Paid n A (Scales.lo w r i) (Scales.hi w r i) w.σ δ := by
  obtain ⟨x,y,z⟩ := exponents w r i
  exact tendsto_natCast_atTop_atTop.eventually (scaled x y z.le ha dp)

end
end CoulombR12.StageDetails
