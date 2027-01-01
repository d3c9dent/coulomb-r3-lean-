import CoulombR12.TwoIntegral.HighPrice
import CoulombR12.TwoIntegral.LowPrice

/-! Uniform I₂ estimates for the two regimes, with neither an order of integration nor a pair-kernel estimate as an input. -/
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

/-- R12 l:inthigh, with a single finite implicit constant fixed before N,
the pair, the scale choices, and any joint compact projection. -/
theorem lemma_inthigh (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (supply : cal.Supply.{0} w.β) (ep : 1 ≤ E) (k : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {i j : V}
        {b : Scales V E} {M Q R s : ℝ} {J₀ : Anchor.Pair} {f : Integrand V},
      Twice G → G.Adj i j → Fintype.card V ≤ k → Cover F G b →
      0 < Q → Q ≤ 2 → High F w A n G i j M Q b R s J₀ f →
      highIntegral G i j f ≤ c * ENNReal.ofReal (DM n M / (thin μ₁ n * Q)^2) := by
  obtain ⟨C,p,t⟩ := uniform F w A cal supply ep
  let K := max 4 (max E C)
  refine ⟨highPrice F C K k,highPrice_fin _ _ _ _,?_⟩
  filter_upwards [t,eventually_ge_atTop 1] with n c l
  intro V _ _ G i j b M Q R s J₀ f g e count cover qp qu h
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast l
  have r : Level n μ₁ E C K (2*C/Q) :=
    ⟨pn,by norm_num [μ₁,μ₀,Tree.d₀,Fan.η],p,le_max_left ..,
      (le_max_right ..).trans (le_max_right ..),(le_max_left ..).trans (le_max_right ..),
      (one_le_div qp).mpr (by linarith)⟩
  exact high_bound c r qp g e cover count h

/-- R12 l:intlow, with H = 3G and ν = a'. This includes the geometric
sum over all permitted diameters and needs no logarithmic loss. -/
theorem lemma_intlow (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (supply : cal.Supply.{0} w.β)
    (ep : 1 ≤ E) (hp : 0 < H) (rn : 0 ≤ R) (k : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V}
        {l : G.Walk x x} {b : Scales V E} {ν : ℝ} {f : Integrand V},
      Twice G → l.IsCycle → Fintype.card V ≤ k → Cover F G b →
      Low F w A n G l R (delay n H ν) b f →
      lowIntegral G f ≤ c * ENNReal.ofReal ((thin μ₀ n)⁻¹ * (n:ℝ)^(1/3+μ₀+2*ν)) := by
  obtain ⟨C,p,t⟩ := uniform F w A cal supply ep
  let K := max 4 (max E C)
  refine ⟨lowPrice F C K R H k,lowPrice_fin _ _ _ _ _ _,?_⟩
  filter_upwards [t,eventually_ge_atTop 1] with n c l
  intro V _ _ G x l b ν f g cy count cover h
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast ‹1 ≤ n›
  have r : Level n μ₀ E C K (C*(n:ℝ)^(1/3:ℝ)) :=
    ⟨pn,by norm_num [μ₀,Tree.d₀,Fan.η],p,le_max_left ..,
      (le_max_right ..).trans (le_max_right ..),(le_max_left ..).trans (le_max_right ..),
      one_le_mul_of_one_le_of_one_le p (Real.one_le_rpow pn (by norm_num))⟩
  exact low_bound c r hp g cy cover count rn h

end
end CoulombR12.TwoIntegral
