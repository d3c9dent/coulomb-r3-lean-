import CoulombR12.TwoCover.Parts
import CoulombR3.Section3.ConfirmIntegral

/-! Each member of the finite cover retains the same joint witness. -/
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
variable (p : Family F) {c : Sym2 V → p.centres}

lemma restrict {h : History F w A n μ} (v : Supported h b B u L τ) (q : τ ∈ p.hit B c) :
    Supported h (p.refineScales b c) B u L τ :=
  ⟨v.inside,v.inj,v.paths,v.mark,fun e a => ⟨q e a,(v.date e a).2⟩⟩

lemma low_part (h : TwoIntegral.Low F w A n G l R d b f) (c : Sym2 V → p.centres) :
    TwoIntegral.Low F w A n G l R d (p.refineScales b c) (p.part b G G f c) := by
  intro J τ m
  obtain ⟨_,q,v,e⟩ := pos m
  obtain ⟨a,d,u,w,z,k,t⟩ := h J τ v
  exact ⟨a,d,e.le.trans u,w,z,p.restrict k q,t⟩

lemma high_part (h : TwoIntegral.High F w A n G i j M Q b R s J₀ f) (c : Sym2 V → p.centres) :
    TwoIntegral.High F w A n G i j M Q (p.refineScales b c) R s J₀
      (p.part b G (outside G (rest i j)) f c) := by
  intro J τ m
  obtain ⟨_,q,v,e⟩ := pos m
  obtain ⟨u,w,z,k,t⟩ := h J τ v
  exact ⟨e.le.trans u,w,z,p.restrict k q,t⟩

lemma zero {p : Family F} {c : Sym2 V → p.centres} (n : ¬Cover F G (p.refineScales b c)) :
    p.part b G B f c = 0 := by
  funext J τ
  simp [part,n]
end Family

end
end CoulombR12.TwoCover
