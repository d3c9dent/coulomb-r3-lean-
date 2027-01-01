import CoulombR12.TwoCover.Basis

/-! A shared edge selects one window for both circuits. Other circuits may use independent windows. -/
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

def Near (F : FlowData a σ) (τ : Sym2 V → ℝ) (X : Finset (Sym2 V)) :=
  ∀ e ∈ X, ∀ f ∈ X, |τ e-τ f| ≤ radius F

/-- Times on the tested edges admit an extension by the single time of h
when it is present. The two tests on that edge use the very same time. -/
def Small (F : FlowData a σ) (G B : SimpleGraph V) (τ : Sym2 V → ℝ) :=
  ∃ (d : Basis G) (ρ : Sym2 V → ℝ),
    (∀ e ∈ B.edgeFinset, τ e = ρ e) ∧
    (∀ e ∈ G.edgeFinset, ρ e ∈ Kick.span (Monitor.clock F)) ∧
    Near F ρ (support d.p) ∧ Near F ρ (support d.q)

namespace Family
variable (p : Family F)

lemma common (e : Sym2 V) (m : e ∈ P₁) (v : Near F τ P₁)
    (u : τ e ∈ Kick.span (Monitor.clock F)) :
    ∃ x : p.centres, ∀ f ∈ P₁, τ f ∈ interval F x.val := by
  obtain ⟨x,h⟩ := p.room _ u
  exact ⟨x,fun f g => h _ (v f g e m)⟩

lemma pair (d : Basis G) (t : ∀ e ∈ G.edgeFinset, τ e ∈ Kick.span (Monitor.clock F))
    (m : Near F τ (support d.p)) (n : Near F τ (support d.q)) :
    ∃ i j : p.centres, (∀ e ∈ support d.p, τ e ∈ interval F i.val) ∧
      (∀ e ∈ support d.q, τ e ∈ interval F j.val) ∧
      (∀ e ∈ support d.p, e ∈ support d.q → i = j) := by
  by_cases h : ∃ e ∈ support d.p, e ∈ support d.q
  · obtain ⟨e,u,v⟩ := h
    obtain ⟨i,l⟩ := p.room _ (t _ (subset d.p d.sub d.first u))
    exact ⟨i,i,fun _ z => l _ (m _ z e u),fun _ z => l _ (n _ z e v),fun _ _ _ => rfl⟩
  obtain ⟨i,u⟩ := p.common _ (Finset.mem_insert_self ..) m
    (t _ (mem_edgeFinset.mpr d.first))
  obtain ⟨j,v⟩ := p.common _ (Finset.mem_insert_self ..) n
    (t _ (mem_edgeFinset.mpr d.second))
  exact ⟨i,j,u,v,fun e m n => (h ⟨e,m,n⟩).elim⟩

theorem select (b : TwoIntegral.Scales V E) (w : B ≤ G) (s₀ : Small F G B τ) :
    ∃ j : Sym2 V → p.centres, Cover F G (p.refineScales b j) ∧
      ∀ e ∈ B.edgeFinset, τ e ∈ p.tag j e := by
  obtain ⟨d,ρ,s,t,m,n⟩ := s₀
  obtain ⟨i,j,u,v,k⟩ := p.pair d t m n
  have z (e : Sym2 V) : ∃ l : p.centres, (e ∈ support d.p → l = i) ∧
      (e ∈ support d.q → l = j) ∧ (e ∈ G.edgeFinset → ρ e ∈ interval F l.val) := by
    by_cases a : e ∈ support d.p
    · exact ⟨i,fun _ => rfl,k e a,fun _ => u e a⟩
    by_cases b : e ∈ support d.q
    · exact ⟨j,fun h => (a h).elim,fun _ => rfl,fun _ => v e b⟩
    by_cases g : e ∈ G.edgeFinset
    · obtain ⟨r,h⟩ := p.room _ (t e g)
      exact ⟨r,fun l => (a l).elim,fun l => (b l).elim,
        fun _ => h _ (by simpa using (radius_pos F).le)⟩
    exact ⟨i,fun _ => rfl,fun l => (b l).elim,fun l => (g l).elim⟩
  choose c h r q using z
  refine ⟨c,⟨fun e => short F _,splits d ?_ ?_⟩,?_⟩
  · intro e a f b
    change p.tag c e = p.tag c f
    rw [tag,tag,h _ a,h _ b]
  · intro e a f b
    change p.tag c e = p.tag c f
    rw [tag,tag,r _ a,r _ b]
  intro e a
  rw [s _ a]
  exact q _ (mem_edgeFinset.mpr (edgeSet_mono w (mem_edgeFinset.mp a)))
end Family

end
end CoulombR12.TwoCover
