import CoulombR12.TwoPrefixes.Scene

/-! One-centre and two-centre estimates on any common measurable set. Each I is evaluated on its own full prefix. -/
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

theorem one (h : Pulse a F) (eq : Q.N = P.N) (z : Q.t₀ = 0)
    (kp : 0 ≤ K) (me : MeasurableSet J) (i : J ⊆ Icc 0 P.t₁) (j : J ⊆ Icc 0 Q.t₁)
    (w : Main a F J) :
    (∫ t in J, |t-F.tau| * secantKernel K P.N (Repeat.radius e t) (Repeat.radius f t)) ≤
      K/a.c * (Real.sqrt (massI e*massI f)+massI f)/F.Q := by
  rw [←impulse_full e rfl,←impulse_full f eq]
  exact (scene h rfl).main_one P.hN kp a.cp (regular f z le_rfl) me i j (fun _ ht => w _ ht)

theorem two (h : Pulse a F) (g : Pulse a G) (eq : Q.N = P.N)
    (kp : 0 ≤ K) (me : MeasurableSet J) (i : J ⊆ Icc 0 P.t₁) (j : J ⊆ Icc 0 Q.t₁)
    (w : Main a F J) (w' : Main a G J) :
    (⨅ u : ℝ, ∫ t in J, |t-u| * secantKernel K P.N (Repeat.radius e t) (Repeat.radius f t)) ≤
      2*(K/a.c)*ceiling a^(2:ℝ)*
        (min (pulseTheta P.N F.p F.Q) (pulseTheta Q.N G.p G.Q))^(1/4:ℝ) :=
  (scene h rfl).both (scene g eq) P.hN kp a.cp (ceiling_one a) me i j
    (fun _ ht => w _ ht) (fun _ ht => w' _ ht)

end
end CoulombR12.TwoPrefixes
