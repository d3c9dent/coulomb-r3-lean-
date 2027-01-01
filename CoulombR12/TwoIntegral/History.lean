import CoulombR12.PairKernel.Theorem
import CoulombR12.ShortRank.Low

/-! The witness for eq:twoint and its uniform constants. -/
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

/-- Parameters of one stopped history. A separate history may be
chosen at every nonzero point of an integral. Within that point the
tree, both chords, all dates and all labels refer to this same stop. -/
structure History (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (n : ℕ) (μ : ℝ) where
  P : GroupSystem n
  hn : 3 ≤ n
  hc : P.cls = fun _ => 0
  x : Free n
  D : ℝ
  Z : ℝ
  Λ : Finset ℝ
  w₀ : Monitor.Targets
  tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x
  start : Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val
  delta : w.δ' ≤ w.p.deltaStar
  term : Graph.Terminal w D Z n
  G : Full n
  β : ℝ
  η : ℝ
  k : ℕ
  o : Option (LocalEdge P)
  final : Admission.terminal w F.base A β η k (labels hn hc) G
  small : η ≤ μ
  range : μ = μ₀ ∨ μ = μ₁
  mode : Regime F.base A μ G hn hc o

lemma History.count (h : History F w A n μ) : h.P.N = (n:ℝ) := h.tr.setup.size

def Uniform (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (E C : ℝ) (n : ℕ) :=
  ∀ {μ : ℝ} (h : History F w A n μ), Conclusion a F.base A h.P E μ C h.G.verts h.o

theorem uniform (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (supply : cal.Supply.{0} w.β) (ep : 1 ≤ E) :
    ∃ C, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Uniform F w A E C n := by
  obtain ⟨C,c,b⟩ := PairKernel.lemma_pairkernel F w A cal supply ep
  refine ⟨C,c,?_⟩
  filter_upwards [b] with n g
  exact fun {_} h => g h.tr h.start h.delta h.term h.final h.small h.range h.mode

/-- The actual test radii (including chord and bridge enlargement),
the clipped velocity scales and the finite-cover choices. -/
structure Scales (V : Type) (E : ℝ) where
  p : Sym2 V → ℝ
  q : Sym2 V → ℝ
  tag : Sym2 V → Set ℝ
  meas : ∀ e, MeasurableSet (tag e)
  pp : ∀ e, 0 < p e
  qp : ∀ e, 0 < q e
  qt : ∀ e, q e ≤ 1
  fit : ∀ e, p e ≤ E*q e

structure Supported (h : History F w A n μ) (b : Scales V E)
    (B : SimpleGraph V) (u : V → Fin n) (L : V → ℝ → PhasePoint) (τ : Sym2 V → ℝ) : Prop where
  inside : ∀ i, u i ∈ h.G.verts
  inj : Injective u
  paths : ∀ i, Admit a h.P E μ (u i) (L i)
  mark : ∀ x y, B.Adj x y → ∃ v : LocalEdge h.P,
    name v = s(u x,u y) ∧ some v ≠ h.o ∧ Dyadic v (b.p s(x,y)) (b.q s(x,y))
  date : ∀ e ∈ B.edgeFinset, τ e ∈ b.tag e ∧ τ e ∈ Kick.span (Monitor.clock F) ∧ τ e ≤ h.P.t₁

end
end CoulombR12.TwoIntegral
