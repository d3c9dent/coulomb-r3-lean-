import CoulombR12.TwoIntegral.Cases

/-! The single free-phase integral with its true joint diameter constraint. -/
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

theorem free_cost (c : Uniform F w A E C n) (r : Level n μ₀ E C K W)
    (le : C*(n:ℝ)^(1/3:ℝ) ≤ W) (g : Twice G) (cy : l.IsCycle) (z : Cover F G b)
    (count : Fintype.card V ≤ k) (rn : 0 ≤ R) (pd : 0 < d)
    (h : Low F w A n G l R d b f) :
    lowIntegral G f ≤ 16 * ShortRank.Model.lowConst (Monitor.clock F) F.field K R k *
      ENNReal.ofReal (W/thin μ₀ n) * ENNReal.ofReal d⁻¹ := by
  by_cases q : ∃ J τ, f J τ ≠ 0
  · obtain ⟨J,τ,t⟩ := q
    obtain ⟨_,_,_,a,u,v,p⟩ := h J τ t
    let m := r.model b true
    have fr (h : History F w A n μ₀) (o : h.o = none) : First h true :=
      fun _ _ q => (by rw [o] at q;contradiction)
    have rd : m.ready (allFree F V) G Finset.univ :=
      v.ready c r (fr a p) (fun _ _ _ q => by rw [p] at q;contradiction)
        z.split z.short (fun _ _ => rfl)
    refine (low_mono (g:=m.lowPoint (Monitor.clock F) F.field G l.edges.toFinset R d) ?_).trans
      (ShortRank.Model.low_bound (data:=ShortTwo.preserves F) g rd count r.large (r.fit b) rn pd cy)
    intro J τ
    by_cases t : f J τ = 0
    · rw [t];exact bot_le
    obtain ⟨j,w,pay,a,u,v,p⟩ := h J τ t
    simp only [ShortRank.Model.lowPoint,ite_eq_left (And.intro j w)]
    exact pay.trans (v.low c r (fr a p) (fun _ => Residence.free _ _ _) le)
  have emp : f = 0 := by
    push Not at q
    exact funext fun J => funext fun τ => q J τ
  rw [emp,low_zero]
  exact bot_le

end
end CoulombR12.TwoIntegral
