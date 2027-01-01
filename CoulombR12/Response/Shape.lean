import CoulombR12.Response.Power
import CoulombR12.Insertion.Determinant

/-! The paired test uses the measured primary heights of both histories, and requires a mark in each. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Response
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {τ : Pins.Times n}
    {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
    {C B ε ν : ℝ} {i j l p : H.verts} {t : ℝ} {x : R3} {χ : Sym2 (Fin n) → Prop}
open Coordinates.Tree Passages
variable {w : Coordinates.Range} {A : Graph.Settings} {r : ℕ}
    {V : VlasovBackground} {F : SimpleGraph H.verts} {ρ : H.verts → ℝ}
    {root : H.verts → H.verts} {k : ℕ} {h Z D : ℝ}
attribute [local irreducible] Coordinates.Range.g Scales.levels Sync.size

def eligible (T : Twin P Q) (V : VlasovBackground) (A : Graph.Settings)
    (w : Coordinates.Range) (r : ℕ) (e : Sym2 (Fin n)) :=
  Extraction.block V A w r (labels T.size T.l.one e) ∧
  Extraction.block V A w r (labels T.size T.r.one e)

def Along (T : Twin P Q) (V : VlasovBackground) (A : Graph.Settings)
    (w : Coordinates.Range) (r : ℕ) (H : Full n) (C ε : ℝ) :=
  Propagation H (duration P Q) ((C+2)*V.T) n ε (exponent V w r) T.kE (eligible T V A w r)

variable (u : Basis L F M root τ ρ) (inc : F ≤ H.coe)
    (lp : M = Pruning.pairs V A w r (labels T.size T.l.one) H)
    (rp : M = Pruning.pairs V A w r (labels T.size T.r.one) H)

include u lp in
theorem wiring : Insertion.Wires T V A H F M L τ := by
  refine ⟨u.ac,?_,fun e g => Tree.Basis.listed e u g⟩
  intro e m
  rw [lp] at m
  exact (Pruning.mem_pairs.mp m).2.1

include u lp rp inc in
theorem scheme
    (scale : duration P Q ≤ V.T)
    (times : ∀ e ∈ H.edgeSet, τ e ≤ duration P Q)
    (choose : ∀ j, root j = j → ρ j ≤ duration P Q)
    (a : Pins.Tracks H V.T τ C)
    (m : Along T V A w r H C ε) :
    Scheme T H L M (Tree.ht F root) τ C V.T ε (exponent V w r) (eligible T V A w r) := by
  refine ⟨u.rooted,u.fits T.ha choose (fun _ _ h => times _ (inc h)),scale,a,
    fun _ _ h => inc (u.adj h),fun i j h n => ?_,fun i j h => ?_,m⟩
  · rw [Layout.anchor,u.other h n]
    rfl
  have h' := h
  rw [lp] at h
  rw [rp] at h'
  exact ⟨(Pruning.pairs_iff.mp h).2,(Pruning.pairs_iff.mp h').2⟩

end
end CoulombR12.Response
