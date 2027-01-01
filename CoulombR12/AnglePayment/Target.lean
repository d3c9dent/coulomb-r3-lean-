import CoulombR12.AnglePayment.Payment
import CoulombR12.PaperPowers.Loss

/-! Use the common printed parameter choice to pay the local target with the full 12 d n_A debit and both bridge exponents. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnglePayment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open FirstEquality (power power_plus power_le)
open TreeVolume (Config)
variable {n : ℕ} {P : GroupSystem n} {A : Graph.Settings} {B : VlasovBackground}
  {cal : Calibration B} {e : LocalEdge P} {N Y Q C δ G d τ ξ : ℝ}
  {w : Coordinates.Range} {Λ : Finset ℝ} {I : Type} [Fintype I]

open PaperPowers
variable {J₀ : ℕ} {ψ ζ : ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Section2.Sync.size Scales.levels

lemma bridges (h : Earlier w J₀ ψ ζ) (a : d = Scales.maximum w ∨ d = 2*w.p.lam) :
    0 < d := by
  rcases a with rfl|rfl
  · have z := Scales.bounds w 0 0
    exact z.1.trans z.2.1
  positivity [h.weight.pos]

theorem margin (h : Earlier w J₀ ψ ζ) (t : τ ≤ w.p.nu) (tp : 0 ≤ τ)
    (a : d = Scales.maximum w ∨ d = 2*w.p.lam) (sub : G ≤ w.g) :
    -1+TwoWeights.loss w+4*ι₀-Fan.η/1000 < -1-10*τ-12*d*G := by
  have p := (both_losses h t a).1
  have x := mul_le_mul_of_nonneg_left sub (show 0 ≤ 12*d by positivity [bridges h a])
  have z : 0 ≤ 100*(w.g:ℝ)*theta J₀ ψ := by unfold theta; positivity [h.marks.pos]
  have num : μ₁/100+4*ι₀ < Fan.η/1000 := by norm_num [Tree.μ₁,Tree.ι₀,Tree.μ₀,Tree.d₀,Fan.η]
  unfold TwoWeights.loss
  linarith only [p,x,z,num,tp]

theorem target (cal : Calibration B) (A : Graph.Settings) (K : ℝ≥0∞) (nn : 1 ≤ (n:ℝ))
    (h : Earlier w J₀ ψ ζ) (t : τ ≤ w.p.nu) (tp : 0 ≤ τ)
    (a : d = Scales.maximum w ∨ d = 2*w.p.lam) (sub : G ≤ w.g) :
    bound cal A K n (TwoWeights.loss w) ≤
      K * ENNReal.ofReal ((price cal A)⁻¹) * ENNReal.ofReal (Real.log n ^ 4) *
      power n (-1-10*τ-12*d*G) :=
  mul_le_mul_right (power_le nn (margin h t tp a sub).le) _

end
end CoulombR12.AnglePayment
