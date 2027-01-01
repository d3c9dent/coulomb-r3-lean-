import CoulombR12.PathProduct.Path
import CoulombR12.PathDetails.Scales
import CoulombR3.Section2.FanBXZ

/-! Simultaneous large tests on a short path, with one optional velocity condition per edge and the original iid product law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ScalePaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 PathProduct ContactRules
variable {B : IntervalBackground} {C b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X V Z U : ℝ → R3} {p q : Scales k} {w : Flags k}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

def big (B : IntervalBackground) (J : Set ℝ) (C b : ℝ) (X V Z U : ℝ → R3)
    (p q : Scales k) (w : Flags k) :=
  {x : Sample k | ∀ i : Fin (k+1), ENNReal.ofReal ((b^2)⁻¹) ≤ test J (w i) C (p i) (q i)
    (start X (position B) x i) (start V (velocity B) x i)
    (finish (position B) x Z i) (finish (velocity B) x U i)}

def score (B : IntervalBackground) (J : Set ℝ) (C : ℝ) (X V Z U : ℝ → R3)
    (p q : Scales k) (w : Flags k) :=
  ∫⁻ x, product B J C X V Z U p q w x ∂law B k

theorem cover (bp : 0 < b) : big B J C b X V Z U p q w ⊆
    {x | 1 ≤ ENNReal.ofReal (b^(2*(k+1))) * product B J C X V Z U p q w x} := by
  intro x hx
  have a : (∏ _ : Fin (k+1), ENNReal.ofReal ((b^2)⁻¹)) ≤ product B J C X V Z U p q w x :=
    Finset.prod_le_prod fun i _ => hx i
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at a
  refine le_trans ?_ (mul_le_mul_right a _)
  rw [pow_mul, ENNReal.ofReal_pow (by positivity),←mul_pow,
    ← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,one_pow]

theorem probability (bp : 0 < b) (mx : Measurable X) (mv : Measurable V)
    (mz : Measurable Z) (mu : Measurable U) :
    law B k (big B J C b X V Z U p q w) ≤
      ENNReal.ofReal (b^(2*(k+1))) * score B J C X V Z U p q w := by
  have m : Measurable (product B J C X V Z U p q w) := product_m mx mv mz mu p q w
  have hc : Measurable (fun z => ENNReal.ofReal (b^(2*(k+1))) * product B J C X V Z U p q w z) :=
    measurable_const.mul m
  have x := mul_meas_ge_le_lintegral₀ (μ:=law B k) hc.aemeasurable 1
  rw [one_mul,lintegral_const_mul _ m] at x
  exact (measure_mono (cover bp)).trans x

end
end CoulombR12.ScalePaths
