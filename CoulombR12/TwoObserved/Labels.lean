import CoulombR12.TwoLayout.High

/-! The slot actually observed on the stopped system and its physical mass. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoObserved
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
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Route w U} {c : Pick r} {g : Mount r}
    {I : Type} [Fintype I] {B : SimpleGraph r.J.verts}
    {b : Deck B I (TwoFee.gate F w H)}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {z : TwoWeights.omitted r → ℝ}
    {L : r.J.verts → ℝ → PhasePoint} {v : TreeVolume.Times r.q}
    {Z : r.J.verts → PhasePoint} {τ : Sym2 r.J.verts → ℝ}

/-- Read the original edge by the original particle labels; the argument
of the pin is the observed time, not the nonnegative part of that time. -/
def atEdge (h : History F w A n μ) (r : Route w U) (e : Sym2 r.J.verts) :=
  labels h.hn h.hc (Sym2.map (code r) e)

def actual (h : History F w A n μ) (r : Route w U) {B : SimpleGraph r.J.verts}
    (s : Slots B (I ⊕ Fin 2)) (i : I ⊕ Fin 2) := atEdge h r (s.edge i)

lemma mapped {e : Sym2 r.J.verts} (m : e ∈ r.J.coe.edgeSet) :
    Sym2.map (code r) e ∈ (Seeds.graphOf r).edgeSet := by
  obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
  exact show (r.J.map U.hom).Adj (code r x) (code r y) from ⟨_,_,m,rfl,rfl⟩

lemma identify {e : Sym2 r.J.verts} (m : e ∈ r.J.coe.edgeSet) :
    name (atEdge h r e) = Sym2.map (code r) e := by
  exact labels_spec h.hn h.hc _ (SimpleGraph.not_isDiag_of_mem_edgeSet ⊤
    (Subgraph.edgeSet_subset _ (mapped m)))

lemma name_at (sub : B ≤ r.J.coe) (i : I ⊕ Fin 2) :
    name (actual h r b.s i) = s(code r (b.x i),code r (b.y i)) := by
  have a := identify (h:=h) (SimpleGraph.edgeSet_mono sub
    (SimpleGraph.mem_edgeFinset.mp (b.s.mem i)))
  rw [b.ends] at a
  rw [actual,b.ends]
  exact a

lemma coded (h : History F w A n μ) (host : h.G = Seeds.graphOf r)
    (x : r.J.verts) : code r x ∈ h.G.verts := by
  rw [host]
  exact VelocityTest.code_mem _ _

lemma inside (host : h.G = Seeds.graphOf r) (sub : B ≤ r.J.coe) (i : I ⊕ Fin 2) :
    (actual h r b.s i).left ∈ h.G.verts := by
  rcases Residence.same_at (name_at (b:=b) (h:=h) sub i) with ⟨x,_⟩|⟨x,_⟩ <;>
    rw [x] <;> exact coded h host _

lemma floor (src : Source h r cal d M) (sub : B ≤ r.J.coe) (i : I ⊕ Fin 2) :
    (n:ℝ)^(-(4*w.α)) ≤ PairKernel.mass F.base A (actual h r b.s i) :=
  src.floor (mapped (SimpleGraph.edgeSet_mono sub (SimpleGraph.mem_edgeFinset.mp (b.s.mem i))))

end
end CoulombR12.TwoObserved
