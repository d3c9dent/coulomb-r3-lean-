import CoulombR12.AnglePayment.Cost

/-! One measurable majorant dominates the weighted factor for every witnessing history with the required lower half-bin and angle, uniformly in the selected history. -/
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

variable {ν : I → Measure RoughPin}
    {E : Set (Config I × PhasePoint)} {K : ℝ≥0∞}

def Paid (cal : Calibration B) (A : Graph.Settings) (w : Coordinates.Range)
    (n : ℕ) (Q : ℝ) (ν : I → Measure RoughPin)
    (E : Set (Config I × PhasePoint)) (K : ℝ≥0∞) :=
  ∃ f : Config I → ℝ≥0∞, Measurable f ∧
    (∀ q z, (q,z) ∈ E → ∀ {P : GroupSystem n} {e : LocalEdge P}
      {Λ : Finset ℝ} {d Y : ℝ}, Dates.Ready cal A w.p Λ d Y P →
      P.N^μ₀ ≤ bulkWeight P B.T A.A e.left e.right → Q/2 ≤ e.initialScale →
      P.N^(-2*ι₀) ≤ angle e →
      ENNReal.ofReal ((n:ℝ)^(TwoWeights.loss w) / Dates.mass B A e) ≤ f q) ∧
    (∫⁻ q, f q ∂(Measure.pi ν).prod volume) ≤ bound cal A K n (TwoWeights.loss w)

theorem scale (wide : 2*w.p.lam ≤ μ₀) (nn : 3 ≤ (n:ℝ)) (qp : 0 < Q)
    (u : AnchorVolume.Majorant ν E (Restoration.R (2*μ₁) n) (fun _ => 1)
      (K * ENNReal.ofReal (Real.log n ^ 3) * ENNReal.ofReal (Q^2) * power n (-Fan.η/1000))) :
    Paid cal A w n Q ν E K := by
  obtain ⟨f,m,h,g⟩ := u
  let H := fee cal A n Q (TwoWeights.loss w)
  refine ⟨fun q => H * f q,measurable_const.mul m,?_,?_⟩
  · intro q z b P e Λ d Y r big bin large
    have l : 1 ≤ f q := h q z b 1 (fun _ _ => le_rfl)
    exact (before r wide big nn qp bin large _).trans (le_mul_of_one_le_right (show 0 ≤ H from bot_le) l)
  rw [lintegral_const_mul _ m]
  exact (mul_le_mul_right g H).trans_eq (cost cal A nn qp _ K)

end
end CoulombR12.AnglePayment
