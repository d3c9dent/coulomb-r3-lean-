import CoulombR12.TwoCover.Preserve

/-! Sum the Borel pieces with no measurable selection of witnesses or of graph routes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoCover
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
open CoulombR12.TwoIntegral hiding Scales
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E C K H D Z M μ Q R d t W N : ℝ}
    {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {X Y : ℝ → PhasePoint} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {V : Type} [Fintype V] [DecidableEq V] {G B : SimpleGraph V}
    {S : Finset V} {i j x y z : V} {u : V → Fin n}
    {L : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ} {e f : Sym2 V}
    {J : V → PhasePoint} {gain : Bool}
variable {P₁ P₂ : Finset (Sym2 V)} {b : TwoIntegral.Scales V E} {s : ℝ}
    {f : Integrand V} {J₀ : Anchor.Pair} {l : G.Walk x x}

namespace Family
variable (p : Family F) {α : ℝ≥0∞}

theorem high (count : Fintype.card V ≤ k) (mf : Measurable (uncurry f))
    (h : TwoIntegral.High F w A n G i j M Q b R s J₀ f)
    (sm : ∀ J τ, f J τ ≠ 0 → Small F G (outside G (rest i j)) τ)
    (price : ∀ {b : TwoIntegral.Scales V E} {g : Integrand V}, Cover F G b →
      TwoIntegral.High F w A n G i j M Q b R s J₀ g → highIntegral G i j g ≤ α) :
    highIntegral G i j f ≤ (p.multiplicity k:ℝ≥0∞)*α := by
  let S := rest i j
  let D := outside G S
  let U := p.part b G D f
  have a (c : Sym2 V → p.centres) : highIntegral G i j (U c) ≤ α := by
    by_cases t : Cover F G (p.refineScales b c)
    · exact price t (p.high_part h c)
    rw [show U c = 0 from zero t,high_zero]
    exact bot_le
  refine (high_mono (g:=fun J τ => ∑ c, U c J τ) (p.dominates b outside_le sm)).trans ?_
  let ν := Measure.pi fun _ : S => (volume : Measure PhasePoint)
  let g (c : Sym2 V → p.centres) (x : S → PhasePoint) := U c (updateFinset 0 S x)
  have m (c) : Measurable (uncurry (g c)) :=
    (p.part_m b G D mf c).comp
      ((measurable_updateFinset.comp measurable_fst).prodMk measurable_snd)
  exact (Paper.time_sums (E:=D.edgeFinset) ν g m a).trans
    (mul_le_mul' (Nat.cast_le.mpr (p.count count)) le_rfl)

theorem low (count : Fintype.card V ≤ k) (mf : Measurable (uncurry f))
    (h : TwoIntegral.Low F w A n G l R d b f) (sm : ∀ J τ, f J τ ≠ 0 → Small F G G τ)
    (price : ∀ {b : TwoIntegral.Scales V E} {g : Integrand V}, Cover F G b →
      TwoIntegral.Low F w A n G l R d b g → lowIntegral G g ≤ α) :
    lowIntegral G f ≤ (p.multiplicity k:ℝ≥0∞)*α := by
  let U := p.part b G G f
  have a (c : Sym2 V → p.centres) : lowIntegral G (U c) ≤ α := by
    by_cases t : Cover F G (p.refineScales b c)
    · exact price t (p.low_part h c)
    rw [show U c = 0 from zero t,low_zero]
    exact bot_le
  refine (low_mono (g:=fun J τ => ∑ c, U c J τ) (p.dominates b le_rfl sm)).trans ?_
  exact (Paper.time_sums (E:=G.edgeFinset) volume U (p.part_m b G G mf) a).trans
    (mul_le_mul' (Nat.cast_le.mpr (p.count count)) le_rfl)
end Family

end
end CoulombR12.TwoCover
