import CoulombR12.TwoLayout.Trees

/-! Both tree translations follow from the comparison initialization, including negative observation dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoLayout
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
variable {n k : ℕ} {a σ E H d μ M Q R δ t ℓ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G B D : SimpleGraph V} {x y i j : V} {e : Sym2 V}
    {u : V → Fin n} {L : V → ℝ → PhasePoint}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {h : History F w A n μ}
    {b : Deck B I E} {Z : V → PhasePoint} {τ : Sym2 V → ℝ}

lemma flip (f : V → PhasePoint) (z : PhasePoint)
    (m : s(x,y) = s(i,j)) (l : f i - f j = z) :
    Signed z (f x - f y) := by
  rcases Sym2.eq_iff.mp m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl l.symm
  exact .inr (l.symm.trans (neg_sub _ _).symm)

def start (F : FlowData a σ) (g : Layout D I) (y₀ : Config I) :=
  g.initial (Monitor.clock F) F.field y₀

lemma low_read (F : FlowData a σ) (g : Layout D I) (y₀ : Config I)
    (i : I) (m : s(x,y) = g.edge i)
    (v : clocks y₀.1 i ∈ Kick.span (Monitor.clock F)) :
    let L := (allFree F V).lines (start F g y₀)
    Signed (y₀.1 i).2 (L x (clocks y₀.1 i) - L y (clocks y₀.1 i)) := by
  apply flip (fun x => Lag.move (Monitor.clock F) F.field (clocks y₀.1 i) (start F g y₀ x))
    _ m
  have f := far_pos g.tree (g.index i).property
  have k := VelocityTest.child (tree:=g.tree) (B:=Monitor.clock F)
    (p:=g.pins y₀.1) (L:=F.field) (s:=g.epoch y₀.1) (z:=y₀.2) f (by rw [g.eq];exact v)
  rw [g.eq] at k
  rw [first_stem f,Lag.move_at v,Lag.move_at v]
  exact sub_eq_of_eq_add' k

def plant (F : FlowData a σ) (n : ℕ) (R s : ℝ) (ξ : Anchor.Pair)
    (g : Frame D I) (j₀ : RoughPin) (o : Others g.slot → RoughPin) :=
  g.plant (Monitor.clock F) F.field (TwoIntegral.anchor F n R s ξ) (merge g.slot j₀ o)

lemma high_read (F : FlowData a σ) (n : ℕ) (R s : ℝ) (ξ : Anchor.Pair)
    (g : Frame D I) (j₀ : RoughPin) (o : Others g.slot → RoughPin)
    (i : Others g.slot) (m : s(x,y) = g.layout.edge i.val) :
    let L := (viewed F n R s ξ g.left g.right).lines (plant F n R s ξ g j₀ o)
    Signed (o i).2 (L x (clocks o i) - L y (clocks o i)) := by
  have d := g.reads i.property (Monitor.clock F) F.field (TwoIntegral.anchor F n R s ξ)
    (merge g.slot j₀ o)
  rw [merge_other] at d
  apply flip (fun x => g.walk (Monitor.clock F) F.field (TwoIntegral.anchor F n R s ξ)
    (merge g.slot j₀ o) x (clocks o i)) _ (m.trans (g.old_line _).symm)
  exact d

end
end CoulombR12.TwoLayout
