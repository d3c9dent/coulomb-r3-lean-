import CoulombR12.ShortTwo.Joint
import CoulombR12.PairKernel.Reward

/-! Change the kernel radius on an arbitrary common time set without separating the two endpoint witnesses. The thin, base and thick radii give the exact shift. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TwoDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles TwoChords Lag
open TwoChords.Residence (base thin thick reserve equivalent)
open Asymptotics
open CoulombR12.Tree (μ₀ μ₁)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n : ℕ} {N a b ℓ x y u v τ ξ δ q r R L K C D E β ψ T p Q G M ε μ σ t s : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint}

lemma pointwise (c : Cutoffs b β R) (h : β ≤ ℓ) (d : 0 ≤ x) :
    b/β * (ℓ/b * ((ℓ+x)^2)⁻¹) ≤
      max ℓ R / b * ((max ℓ R+x)^2)⁻¹ := by
  have bp := c.pos
  have mp := c.mid
  have lp := mp.trans_le h
  have up : ℓ ≤ max ℓ R := le_max_left ..
  have hp := lp.trans_le up
  have z : b*max ℓ R ≤ β*ℓ := by
    rcases max_choice ℓ R with e|e
    · rw [e]
      exact mul_le_mul_of_nonneg_right c.small lp.le
    rw [e]
    exact c.shift.trans (by rw [sq];exact mul_le_mul_of_nonneg_left h mp.le)
  have x₁ : ℓ*(max ℓ R+x) ≤ max ℓ R*(ℓ+x) := by
    linarith only [mul_le_mul_of_nonneg_right up d]
  have x₂ := pow_le_pow_left₀ (by positivity) x₁ 2
  rw [mul_pow,mul_pow] at x₂
  have x₃ : b*(ℓ^2*(max ℓ R+x)^2) ≤ β*ℓ*max ℓ R*(ℓ+x)^2 := (mul_le_mul_of_nonneg_left x₂ bp.le).trans
    (by
      rw [sq (max ℓ R),←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z hp.le)
        (sq_nonneg (ℓ+x)))
  field_simp
  apply le_of_mul_le_mul_left _ lp
  linarith only [x₃]

theorem enlarge (c : Cutoffs b β R) (h : β ≤ ℓ) (J : Set ℝ) (X Z : ℝ → PhasePoint) :
    ENNReal.ofReal (b/β) * peak J b ℓ X Z ≤ peak J b (max ℓ R) X Z := by
  rw [TwoChords.peak,TwoChords.peak,BTest,BTest,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  have a := c.pos
  have u := c.mid
  have l := u.trans_le h
  have m := l.trans_le (le_max_left ℓ R)
  simp only [BIntegrand]
  rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ ℓ/b),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (pointwise c h (norm_nonneg _))

theorem scales (nn : 1 ≤ N) (mp : 0 ≤ μ) :
    thick μ N / base μ N = base μ N / thin μ N ∧
    (∀ ℓ ≥ base μ N, ENNReal.ofReal (thin μ N / base μ N) * peak J (thin μ N) ℓ X Z ≤
      peak J (thin μ N) (max ℓ (thick μ N)) X Z) := by
  refine ⟨?_,fun _ hl => enlarge (ShortTwo.cutoffs nn mp) hl J X Z⟩
  have np := zero_lt_one.trans_le nn
  rw [thick,base,Residence.thin,←Real.rpow_sub np,←Real.rpow_sub np]
  congr 1
  ring

end
end CoulombR12.TwoDetails
