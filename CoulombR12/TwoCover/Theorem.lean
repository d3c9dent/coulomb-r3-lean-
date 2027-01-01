import CoulombR12.TwoCover.Sum

/-! Uniform estimates from short fundamental spans alone, with no prescribed cover as input. -/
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

/-- R12 l:inthigh, with a single finite implicit constant fixed before N,
the pair, the scale choices, and any joint compact projection. -/
theorem small_inthigh (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (supply : cal.Supply.{0} w.β) (ep : 1 ≤ E) (k : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {i j : V}
        {b : TwoIntegral.Scales V E} {M Q R s : ℝ} {J₀ : Anchor.Pair} {f : Integrand V},
      Twice G → G.Adj i j → Fintype.card V ≤ k → Measurable (uncurry f) →
      (∀ J τ, f J τ ≠ 0 → Small F G (outside G (rest i j)) τ) →
      0 < Q → Q ≤ 2 → TwoIntegral.High F w A n G i j M Q b R s J₀ f →
      highIntegral G i j f ≤ c * ENNReal.ofReal (TwoIntegral.DM n M / (thin μ₁ n * Q)^2) := by
  obtain ⟨p⟩ := exists_family F
  obtain ⟨c,v,h⟩ := TwoIntegral.lemma_inthigh F w A cal supply ep k
  refine ⟨(p.multiplicity k:ℝ≥0∞)*c, ENNReal.mul_ne_top (by finiteness) v,?_⟩
  filter_upwards [h] with n b
  intro V _ _ G i j s₀ M Q R s J₀ f g e count mf m qp qu w
  rw [mul_assoc]
  exact p.high count mf w m (fun {_ _} t z => b g e count t qp qu z)

/-- R12 l:intlow, with H = 3G and ν = a'. This includes the geometric
sum over all permitted diameters and needs no logarithmic loss. -/
theorem small_intlow (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (supply : cal.Supply.{0} w.β)
    (ep : 1 ≤ E) (hp : 0 < H) (rn : 0 ≤ R) (k : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V}
        {l : G.Walk x x} {b : TwoIntegral.Scales V E} {ν : ℝ} {f : Integrand V},
      Twice G → l.IsCycle → Fintype.card V ≤ k → Measurable (uncurry f) →
      (∀ J τ, f J τ ≠ 0 → Small F G G τ) →
      TwoIntegral.Low F w A n G l R (delay n H ν) b f →
      lowIntegral G f ≤ c * ENNReal.ofReal ((thin μ₀ n)⁻¹ * (n:ℝ)^(1/3+μ₀+2*ν)) := by
  obtain ⟨p⟩ := exists_family F
  obtain ⟨c,v,h⟩ := TwoIntegral.lemma_intlow F w A cal supply ep hp rn k
  refine ⟨(p.multiplicity k:ℝ≥0∞)*c, ENNReal.mul_ne_top (by finiteness) v,?_⟩
  filter_upwards [h] with n b
  intro V _ _ G x l s₀ ν f g cy count mf m w
  rw [mul_assoc]
  exact p.low count mf w m (fun {_ _} t z => b g cy count t z)

end
end CoulombR12.TwoCover
