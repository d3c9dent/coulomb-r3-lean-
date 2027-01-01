import CoulombR12.Pruning.Tags

/-! The protected matching for the marked height gap, using the modified graph weights. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Pruning
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync Moments
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (edge)
open CoulombR3.Section4.Marginal (Free)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
    {F : FlowData a T} {x₀ : Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
variable {η : ℝ}

def pairs (B : VlasovBackground) (u : Settings) (r : Coordinates.Range) (l : ℕ)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) :=
  H.coe.deleteEdges {e | ¬Extraction.block B u r l (f (embedEdge H e))}

theorem sub : pairs B u r l f H ≤ H.coe := deleteEdges_le _

theorem mem_pairs {q : Sym2 H.verts} : q ∈ (pairs B u r l f H).edgeSet ↔
    q ∈ H.coe.edgeSet ∧ Extraction.block B u r l (f (embedEdge H q)) := by
  rw [pairs,SimpleGraph.edgeSet_deleteEdges,Set.mem_sdiff]
  exact and_congr_right fun _ => not_not

theorem pairs_iff {v w : H.verts} : (pairs B u r l f H).Adj v w ↔
    H.Adj v w ∧ Extraction.block B u r l (f s(v.val,w.val)) :=
  mem_pairs (q:=s(v,w))

theorem peaks (h : Graph.Setup P) (b : Before B P u.Tbar u.A u.ψ u.ε Λ)
    (room : 0 ≤ min u.κ (10*u.a)) (lone : IsSingle B u P)
    (r : Coordinates.Range) (l : ℕ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Blocks.Peak H.coe (pairs B u r l (labels hn hc) H)
      (sums B u (labels hn hc) P.t₁ ∘ embedEdge H) := by
  intro i j m k a ne
  have ij : i.val ≠ j.val := fun eq => m.ne (Subtype.ext eq)
  have jk : j.val ≠ k.val := fun eq => a.ne (Subtype.ext eq)
  have adj := shared hn hc ij jk (fun eq => ne (embed_inj H eq))
  have tag := (pairs_iff.mp m).2.1
  exact (peak_upper h b room lone tag adj).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt (by linarith [h.n₃] : 1 < P.N) (factor_lower B u)).trans_le
      (peak_lower h tag))

theorem heavy (h : Graph.Setup P) (tiny : r.p.nu < u.ψ/10^8) (l : ℕ)
    (q : Sym2 H.verts) (m : q ∈ (pairs B u r l f H).edgeSet) :
    P.N^r.p.nu < sums B u f P.t₁ (embedEdge H q) :=
  (Real.rpow_lt_rpow_of_exponent_lt (by linarith [h.n₃] : 1 < P.N)
    (by linarith [u.pp,factor_lower B u] : r.p.nu < inflation B u.ψ)).trans_le
      (peak_lower h (mem_pairs.mp m).2.1)

theorem free_unmarked {I : H.coe.Subgraph} {q : Sym2 I.verts}
    (off : ¬marked B u.ψ (f (embedEdge H (embedEdge I q)))) :
    q ∉ ((pairs B u r l f H).comap (Subtype.val : I.verts → H.verts)).edgeSet := by
  intro h
  apply off
  apply (mem_pairs (B:=B) (u:=u) (f:=f) (H:=H) (r:=r) (l:=l) (q:=embedEdge I q) |>.mp _).2.1
  induction q using Sym2.inductionOn with
  | _ x y => exact h

end
end CoulombR12.Pruning
