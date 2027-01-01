import CoulombR12.TwoIntegral.Prefix

/-! A single admissible occurrence supplies all the charges used on its observation dates. -/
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

variable {h : History F w A n μ} {b : Scales V E}
    {L₁ : Scene (Monitor.clock F) V}

/-- The short intervals may differ between separate cycles. -/
structure Cover (F : FlowData a σ) (G : SimpleGraph V) (b : Scales V E) : Prop where
  short : ∀ e, ShortTwo.Short F.field (b.tag e)
  split : CoverCuts.Splits b.tag G Finset.univ

theorem of_paths (tr : G.IsAcyclic) (color : CoverCuts.Assigned b.tag G B)
    (short : ∀ e, ShortTwo.Short F.field (b.tag e)) : Cover F B b :=
  ⟨short,color.splits tr⟩

def Priced (h : History F w A n μ) (u : V → Fin n) (S : Finset V) (C W : ℝ) :=
  ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ g : LocalEdge h.P, ∃ Q : ℝ,
    h.o = some g ∧ name g = s(u x,u y) ∧ g.initialScale ≤ Q ∧ Q ≤ 2*g.initialScale ∧ C/Q ≤ W

namespace Supported
variable (v : Supported h b B u L τ) (c : Uniform F w A E C n)
    (r : Level n μ E C K W) (fr : First h gain)
include v c r fr

lemma ready (av : Avoid h u S) (sp : CoverCuts.Splits b.tag B S)
    (sh : ∀ e, ShortTwo.Short L₁.field (b.tag e))
    (free : ∀ i ∈ S, L₁.view i = path (Monitor.clock F) L₁.field) :
    (r.model b gain).ready L₁ B S := by
  refine ⟨free,?_,?_,sp,sh⟩
  · intro i m j k a d ne
    obtain ⟨e,l,r₁,t⟩ := v.mark i j a
    obtain ⟨f,p,r₂,y⟩ := v.mark i k d
    have g := (c h).adjacent (v.inside i) (v.inside j) (v.inside k)
      l t p y (v.inj.ne ne) r₁ r₂ (av i m)
    rw [h.count] at g
    exact g
  intro g i j m
  obtain ⟨e,l,r₁,t⟩ := v.mark i j m
  have d := ((c h).direct (v.inside i) (v.inside j) l
    ⟨r₁,fun f hf _ => fr g f hf⟩ t (v.paths i) (v.paths j)).1
  rw [h.count] at d
  exact d

lemma accepted (mv : ∀ i, Moves (Monitor.clock F) (L i))
    (fee : Priced h u S C W) (dt : t ∈ Kick.span (Monitor.clock F)) (st : t ≤ h.P.t₁) :
    t ∈ (r.model b gain).window (Monitor.clock F) B S L := by
  refine ⟨dt,fun _ _ a => v.direct c r fr mv a dt st,?_⟩
  intro i p j q ne
  obtain ⟨g,Q,o,l,f,u,z⟩ := fee _ (mem_live.mp p).1 _ (mem_live.mp q).1 ne
  exact cap r b gain h.count ((c h).fixed o l f u (v.paths i) (v.paths j)).2 z st

omit c fr in
lemma major (U : Set ℝ) (a : ∀ e ∈ B.edgeFinset, τ e ∈ U) :
    b.product B L τ ≤ (r.model b gain).stamped B.edgeFinset U L τ := by
  refine Finset.prod_le_prod fun e m => ?_
  rw [indicator_of_mem (show τ e ∈ (r.model b gain).tag e ∩ U from ⟨(v.date e m).1,a e m⟩)]
  exact b.below r L gain e _

lemma high (mv : ∀ i, Moves (Monitor.clock F) (L i)) (fee : Priced h u S C W) :
    b.product B L τ ≤ (r.model b gain).stamped B.edgeFinset
      ((r.model b gain).window (Monitor.clock F) B S L) L τ :=
  v.major (gain:=gain) r _ fun e m => v.accepted c r fr mv fee (v.date e m).2.1 (v.date e m).2.2

lemma low (mv : ∀ i, Moves (Monitor.clock F) (L i)) (fee : C*(n:ℝ)^(1/3:ℝ) ≤ W) :
    b.product B L τ ≤ (r.model b gain).stamped B.edgeFinset
      ((r.model b gain).strict (Monitor.clock F) B L) L τ := by
  refine v.major (gain:=gain) r _ ?_
  intro e m
  obtain ⟨_,dt,st⟩ := v.date e m
  refine ⟨v.accepted c r fr mv (fun i k => (k (Finset.mem_univ i)).elim) dt st,?_⟩
  intro i j d
  have z := ((c h).all (v.inside i) (v.inside j) (v.inj.ne d) (v.paths i) (v.paths j)).2
  rw [h.count] at z
  exact cap r b gain h.count z fee st
end Supported

end
end CoulombR12.TwoIntegral
