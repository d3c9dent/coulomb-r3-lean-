import CoulombR12.TwoPrefixes.Interpolation

/-! The estimates at the two physical centres also give the one-third power on every common measurable subinterval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TwoPrefixes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages PulseDetails CoulombR3.Section2.Repeat
variable {n k : ℕ} {P : GroupSystem n} {Q : GroupSystem k}
  {e : LocalEdge P} {f : LocalEdge Q}
  {F : Profile P e.left e.right} {G : Profile Q f.left f.right}
  {B : VlasovBackground} {T Tbar A₀ K L Θ R ℓ H M A β W γ ε s t b d : ℝ}
  {J : Set ℝ} {a : Constants T}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

theorem third (h : Pulse a F) (g : Pulse a G) (eq : Q.N = P.N)
    (kp : 0 ≤ K) (me : MeasurableSet J) (i : J ⊆ Icc 0 P.t₁) (j : J ⊆ Icc 0 Q.t₁)
    (w : Main a F J) (w' : Main a G J) :
    (⨅ u : ℝ, ∫ t in J, |t-u| * secantKernel K P.N (Repeat.radius e t) (Repeat.radius f t)) ≤
      2*(K/a.c)*ceiling a^2*
        (min (pulseTheta P.N F.p F.Q) (pulseTheta Q.N G.p G.Q))^(1/3:ℝ) := by
  let X := scene h rfl
  let Y := scene g eq
  have first := X.main_one P.hN kp a.cp Y.reg me i j (fun _ ht => w _ ht)
  have other := Y.main_one P.hN kp a.cp X.reg me j i (fun _ ht => w' _ ht)
  rw [Mixed.swap] at other
  have u := Mixed.centred P.hN kp X.reg Y.reg me i j
  exact third_scalar (div_nonneg kp a.cp.le) (ceiling_one a) X.speed Y.speed
    (impulse_nn P.hN X.reg) (impulse_nn P.hN Y.reg) X.bound Y.bound X.cap Y.cap
    X.nonneg Y.nonneg ((u X.τ).trans first) ((u Y.τ).trans other)

end
end CoulombR12.TwoPrefixes
