import CoulombR12.CyclePowers.Height

/-! Both printed launch:twocosts and their slack. The exponents in the hypothesis of the cost computation are the printed ones. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchPrice
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N M C K b p q r u v s t θ η μ δ α τ ι ψ L A S D E ε : ℝ}

def base (N : ℝ) := Marks.raw N (-2*μ₀)
def cut (N : ℝ) := N^(-ud)
def scale (N : ℝ) := N^(-(0.4992:ℝ))
def gap (N : ℝ) := N^(-(0.4:ℝ))
def split (N : ℝ) := N^(-(0.28:ℝ))
def pay (N : ℝ) := ((base N)⁻¹)^2 * cut N

lemma positive (np : 0 < N) :
    0 < base N ∧ 0 < cut N ∧ 0 < scale N ∧ 0 < gap N ∧ 0 < split N ∧ 0 < pay N := by
  unfold pay base Marks.raw cut scale gap split
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity,by positivity⟩

lemma one (n₁ : 1 ≤ N) : cut N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos n₁ (neg_nonpos.mpr ud_pos.le)

lemma inverse (np : 0 < N) : ((base N)⁻¹)^2 = N^(1+4*μ₀) := by
  unfold base Marks.raw
  rw [←Real.rpow_neg np.le,←Real.rpow_mul_natCast np.le]
  congr 1
  push_cast
  ring

lemma cost (np : 0 < N) : pay N = N^(1+4*μ₀-ud) := by
  rw [pay,inverse np,cut,←Real.rpow_add np,sub_eq_add_neg]

lemma power_le (n₁ : 1 ≤ N) (a : η ≤ 1+4*μ₀-ud) : N^η ≤ pay N := by
  rw [cost (zero_lt_one.trans_le n₁)]
  exact Real.rpow_le_rpow_of_exponent_le n₁ a

theorem twocosts (np : 0 < N) :
    pay N*N^(δ+ψ)*Marks.raw N μ₀ ^ 4 = N^(-1-ud+8*μ₀+δ+ψ) ∧
    pay N*N^(-2+24*μ₀+8*α+δ) = N^(-1-ud+28*μ₀+8*α+δ) := by
  rw [cost np,Marks.raw,←Real.rpow_mul_natCast np.le]
  simp only [←Real.rpow_add np]
  constructor <;> congr 1 <;> push_cast <;> ring

lemma budget (an : 0 ≤ α) (pn : 0 ≤ ψ) (room : 8*α+δ+ψ+L ≤ μ₀) :
    -1-ud+8*μ₀+δ+ψ+L < -1-ud/2 ∧
    -1-ud+28*μ₀+8*α+δ+L < -1-ud/2 := by
  have t : 30*μ₀ < ud/2 := by norm_num [μ₀,Tree.d₀,Fan.η,ud]
  constructor <;> linarith [CyclePowers.exponent_ratio.1]

end
end CoulombR12.LaunchPrice
