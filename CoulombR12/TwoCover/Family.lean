import CoulombR12.TwoIntegral.Theorem

/-! Finite overlapping time cover chosen before the particle number and graph. -/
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

def radius (F : FlowData a σ) := Local.localTime F.field.lip / 4

lemma radius_pos (F : FlowData a σ) : 0 < radius F :=
  div_pos (Local.localTime_pos F.field.lip_nonneg) (by norm_num)

def interval (F : FlowData a σ) (x : ℝ) := ball x (2*radius F)

lemma short (F : FlowData a σ) (x : ℝ) : ShortTwo.Short F.field (interval F x) := by
  intro t m u v
  rw [←Real.dist_eq]
  have a := mem_ball.mp m
  have b := mem_ball.mp v
  exact (dist_triangle_right _ _ x).trans (by unfold radius at a b;linarith)

structure Family (F : FlowData a σ) where
  centres : Finset ℝ
  covers : ∀ t ∈ Kick.span (Monitor.clock F), ∃ z : centres, dist t z.val < radius F

lemma exists_family (F : FlowData a σ) : Nonempty (Family F) := by
  let J (t : ℝ) := ball t (radius F)
  have cov : Kick.span (Monitor.clock F) ⊆ ⋃ t, J t :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (radius_pos F)⟩
  obtain ⟨S,h⟩ := isCompact_Icc.elim_finite_subcover J (fun _ => isOpen_ball) cov
  refine ⟨S,fun t m => ?_⟩
  obtain ⟨x,a,y⟩ := mem_iUnion₂.mp (h m)
  exact ⟨⟨x,a⟩,mem_ball.mp y⟩

namespace Family
variable (p : Family F)

lemma room (t : ℝ) (m : t ∈ Kick.span (Monitor.clock F)) :
    ∃ z : p.centres, ∀ s, |s-t| ≤ radius F → s ∈ interval F z.val := by
  obtain ⟨z,d⟩ := p.covers t m
  refine ⟨z,fun s l => mem_ball.mpr ((dist_triangle s t z.val).trans_lt ?_)⟩
  rw [Real.dist_eq s t]
  linarith

def tag (j : Sym2 V → p.centres) (e : Sym2 V) := interval F (j e).val

def refineScales (b : TwoIntegral.Scales V E) (j : Sym2 V → p.centres) :
    TwoIntegral.Scales V E :=
  { b with tag := p.tag j, meas := fun _ => isOpen_ball.measurableSet }

end Family

end
end CoulombR12.TwoCover
