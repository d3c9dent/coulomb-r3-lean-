import CoulombR12.TwoIntegral.Cases

/-! Integrate all free vertices after freezing both paths of the heavy edge. -/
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

variable {b : Scales V E} {s : ℝ} {J₀ : Anchor.Pair} {f : Integrand V} {l : G.Walk x x}

theorem frozen_cost (c : Uniform F w A E C n) (r : Level n μ₁ E C K W)
    (le : C/Q ≤ W) (g : Twice G) (e : G.Adj i j) (z : Cover F G b)
    (h : High F w A n G i j M Q b R s J₀ f) :
    highIntegral G i j f ≤
      (r.model b (tier M)).allowance (Monitor.clock F) (rest i j).card := by
  by_cases q : ∃ J τ, f J τ ≠ 0
  · obtain ⟨J,τ,t⟩ := q
    obtain ⟨_,a,u,v,p⟩ := h J τ t
    obtain ⟨root,live⟩ := CoverCuts.pair_rank g e
    let D := outside G (rest i j)
    let B := Monitor.clock F
    let H := viewed F n R s J₀ i j
    let m := r.model b (tier M)
    have rd : m.ready H D (rest i j) :=
      v.ready c r (p.first r.n₁) (p.avoid v.inj) (z.split.pair e) z.short
        (free_on F i j (continuous F n R s J₀))
    let w' : Integrand V := fun J => m.stamped D.edgeFinset
      (m.window B D (rest i j) (H.lines J)) (H.lines J)
    refine (high_mono (g:=w') ?_).trans (ShortRank.Model.high_bound root rd live 0)
    intro J τ
    by_cases t : f J τ = 0
    · rw [t];exact bot_le
    obtain ⟨pay,d,u,v,q⟩ := h J τ t
    have m₁ := paths F i j (continuous F n R s J₀)
      (coupled F (zero_lt_one.trans_le r.n₁) R s J₀) J
    exact pay.trans (v.high c r (q.first r.n₁) m₁ (q.priced le))
  have emp : f = 0 := by
    push Not at q
    exact funext fun J => funext fun τ => q J τ
  rw [emp,high_zero]
  exact bot_le

end
end CoulombR12.TwoIntegral
