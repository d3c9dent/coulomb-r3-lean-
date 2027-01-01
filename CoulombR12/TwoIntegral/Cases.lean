import CoulombR12.TwoIntegral.Tier

/-! Eq. twoint as nested Lebesgue integrals with arbitrary witness-compatible restrictions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open TreeVolume
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords hiding Model Scene
open TwoChords.CoreGraph SimpleGraph Section2.Sync
open TwoChords.Residence (base thin thick Moves)
open CoulombR3.Section4.Marginal (Free)
open VelocityTest Reduction
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open CoulombR12.ShortRank (Model Scene)
open CoulombR12.PairKernel (Admit Conclusion Regime Dyadic Speed Tight)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E C K H D Z M μ Q R d t W N : ℝ}
    {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {X Y : ℝ → PhasePoint} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {V : Type} [Fintype V] [DecidableEq V] {G B : SimpleGraph V}
    {S : Finset V} {i j x y z : V} {u : V → Fin n}
    {L : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ} {e f : Sym2 V}
    {J : V → PhasePoint} {gain : Bool}

open Anchor
abbrev Integrand (V : Type) := (V → PhasePoint) → (Sym2 V → ℝ) → ℝ≥0∞

def highIntegral (G : SimpleGraph V) (i j : V) (f : Integrand V) :=
  ShortRank.Model.mass (rest i j)
    (fun z => ShortRank.Model.timeMass (outside G (rest i j)).edgeFinset (f z)) 0

def lowIntegral (G : SimpleGraph V) (f : Integrand V) :=
  ∫⁻ z, ShortRank.Model.timeMass G.edgeFinset (f z)

def anchor (F : FlowData a σ) (n : ℕ) (R s : ℝ) (z : Pair) :=
  followOnInterval F.extended n R s z

lemma continuous (F : FlowData a σ) (n : ℕ) (R s : ℝ) (z : Pair) :
    Continuous (anchor F n R s z) :=
  (follow_cont F.extended n R).comp (f:=fun t : ℝ => ((s,z),t))
    (continuous_const.prodMk continuous_id)

def viewed (F : FlowData a σ) (n : ℕ) (R s : ℝ) (z : Pair) (i j : V) :=
  frozen F i j (continuous F n R s z)

def allFree (F : FlowData a σ) (V : Type) : Scene (Monitor.clock F) V :=
  ShortRank.Model.allFree (ShortTwo.preserves F) V

/-- Arbitrary restrictions are allowed. A single complete history at each
point witnesses every retained observation and the one fixed comparison pair. -/
def High (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (n : ℕ) (G : SimpleGraph V) (i j : V) (M Q : ℝ) (b : Scales V E)
    (R s : ℝ) (z : Pair) (f : Integrand V) :=
  ∀ J τ, f J τ ≠ 0 →
    let L := (viewed F n R s z i j).lines J
    f J τ ≤ b.product (outside G (rest i j)) L τ ∧
    ∃ (h : History F w A n μ₁) (u : V → Fin n),
      Supported h b (outside G (rest i j)) u L τ ∧ Heavy h u i j M Q

/-- The diameter test and both chord dates remain inside the same integral. -/
def Low (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (n : ℕ) (G : SimpleGraph V) (l : G.Walk x x) (R d : ℝ) (b : Scales V E)
    (f : Integrand V) :=
  ∀ J τ, f J τ ≠ 0 →
    let L := (allFree F V).lines J
    J ∈ Lag.boxPhase R V ∧ Wide l.edges.toFinset τ d ∧ f J τ ≤ b.product G L τ ∧
    ∃ (h : History F w A n μ₀) (u : V → Fin n),
      Supported h b G u L τ ∧ h.o = none

lemma high_mono {f g : Integrand V} (sub : ∀ J τ, f J τ ≤ g J τ) :
    highIntegral G i j f ≤ highIntegral G i j g := by
  unfold highIntegral ShortRank.Model.mass ShortRank.Model.timeMass lmarginal
  exact lintegral_mono fun _ => lintegral_mono fun _ => sub _ _

lemma low_mono {f g : Integrand V} (sub : ∀ J τ, f J τ ≤ g J τ) :
    lowIntegral G f ≤ lowIntegral G g := by
  unfold lowIntegral ShortRank.Model.timeMass lmarginal
  exact lintegral_mono fun _ => lintegral_mono fun _ => sub _ _

@[simp] lemma high_zero : highIntegral G i j 0 = 0 := by
  simp [highIntegral,ShortRank.Model.mass,ShortRank.Model.timeMass,lmarginal]

@[simp] lemma low_zero : lowIntegral G 0 = 0 := by
  simp [lowIntegral,ShortRank.Model.timeMass,lmarginal]

end
end CoulombR12.TwoIntegral
