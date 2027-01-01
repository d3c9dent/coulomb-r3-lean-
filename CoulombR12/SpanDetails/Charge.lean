import CoulombR12.SpanDetails.Physical
import CoulombR12.CycleLong.Charged

/-! Cubic enlargement of the integrated Hilbert–Schmidt square on separated lags, including negative shear and the measured logarithmic factor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N C Q M p q r h R K δ α ψ ε ι τ L : ℝ} {n : ℕ}

open Passages Passages.Angles Returns
open CoulombR3.Section2.Background
open ClampedField (Scale)
attribute [local irreducible] Force.go Density.move
variable {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground} {cal : Calibration B}
    {f : Profile P e.left e.right} {T σ C₇ a D d β η u : ℝ} {U : Force T} {A : Graph.Settings}
    {Z : Set PhasePoint} {F : FlowData a T} {S : Scale}

open CycleBox CycleLocal CycleLong
def factor (N M L : ℝ) := 1+L*Marks.raw N (M/2)/SpanPrices.floor N μ₁

lemma enough (np : 0 < N) (lp : 0 ≤ L) (rl : SpanPrices.floor N μ₁ ≤ r)
    (size : U.cost ≤ L*Marks.raw N (M/2)) :
    1 ≤ factor N M L ∧ U.cost ≤ factor N M L*r := by
  have a := SpanPrices.base np μ₁
  have b : 0 < Marks.raw N (M/2) := by unfold Marks.raw;positivity
  have c : 1 ≤ factor N M L := le_add_of_nonneg_right (by positivity)
  refine ⟨c,?_⟩
  apply le_trans (b:=factor N M L * SpanPrices.floor N μ₁) _ (by gcongr)
  rw [factor,add_mul,one_mul,div_mul_cancel₀ _ a.ne']
  exact size.trans (le_add_of_nonneg_left a.le)

theorem long_square {Y : Density T} (w : Price Y Z a d D β η n)
    (np : 0 < N) (lp : 0 ≤ L) (unit : U.cost ≤ 1)
    (size : U.cost ≤ L*Marks.raw N (M/2)) (rl : SpanPrices.floor N μ₁ ≤ r)
    (pp : 0 < p) (l : p ≤ D) (qp : 0 < q) (k : (n:ℝ)^(-β) ≤ r) (up : 0 < u) :
    (∫⁻ t in far a T d p q r u, energy Z (orbit Y U) p q r u t) ≤
      ENNReal.ofReal ((n:ℝ)^η * (1+L*Marks.raw N (M/2)/SpanPrices.floor N μ₁)^3 /
        (q*u)^3) := by
  have ⟨b,c⟩ := enough np lp rl size
  exact w U (factor N M L) p q r u unit b c pp l qp k up

/-- Apply the long-lag square estimate with the actual comparison at one
endpoint, to either orientation, retaining both observation times. -/
theorem measured (m : CoreEstimate.Match cal f) (rn : S.n = P.N)
    (b : RetainedForce.Bin f C₇ S.c S.p S.q) (n₃ : 3 ≤ P.N)
    (bill : Dates.mass B A e ≤ 2*P.N^M) (ang : angle e ≤ P.N^(-2*ι₀))
    (fast : P.N^(-32*μ₁) ≤ 2*e.initialScale)
    (small : (64/S.c^2)*P.N^(-2*ι₀) ≤ 1)
    (t : 0 ≤ T) (h : S.small ≤ 1/4) (hs : σ ∈ Icc 0 T) (y v : R3) (o : Bool)
    {Y : Density T} (w : Price Y Z a d D β η n)
    (rl : SpanPrices.floor P.N μ₁ ≤ r) (pp : 0 < p) (l : p ≤ D) (qp : 0 < q)
    (k : (n:ℝ)^(-β) ≤ r) (up : 0 < u) :
    (∫⁻ s in far a T d p q r u, energy Z
      (orbit Y (CoreForce.orient o (field S t h σ y v))) p q r u s) ≤
    ENNReal.ofReal ((n:ℝ)^η * (factor P.N M (multiplier cal A S.c P.N))^3 / (q*u)^3) := by
  have ⟨c,z⟩ := costs m rn b n₃ bill ang fast (oriented S t h hs y v o)
  exact long_square w P.hN (multiplier_nn ..) (c.trans small) z rl pp l qp k up

end
end CoulombR12.SpanDetails
