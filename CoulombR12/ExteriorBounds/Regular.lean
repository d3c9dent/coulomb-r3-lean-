import CoulombR12.ExteriorBounds.Matching

/-! Regular exterior edges and shared initial phases, including histories of different lengths. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}

def regular (T : Twin P Q) (B : VlasovBackground) (w : Coordinates.Range) (A : Settings) :=
  {e : Sym2 (Fin n) | ¬Marks.marked B A.ψ (l T e) ∧
    Marks.moment 2 (l T e) (rgt T e) ≤ (n:ℝ)^(-w.σ)}

structure Pair (T : Twin P Q) (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (H : Full n) (Λ : Finset ℝ) (d M ε C : ℝ) : Prop where
  left : Side w D A Λ d M ε H T.size T.l.one
  right : Side w D A Λ d M ε H T.size T.r.one
  outside : ∀ i ∉ H.verts, Orbit.history P 0 i = Orbit.history Q 0 i
  flags : Graph.flags B A.ψ (l T) = Graph.flags B A.ψ (rgt T)
  price : Centres.Price D A n
  secant : Centres.Secant B w C
  allow : Allow D w A ε n
  match_set : IsMatching LocalEdge.Adj {e : LocalEdge P | Marks.marked B A.ψ e ∨ e ∈ Marks.matching D P w.p}

lemma codes (ne : ¬ e.IsDiag) (h : ∀ i ∈ e, Orbit.history P 0 i = Orbit.history Q 0 i)
    (T : Twin P Q) :
    Marks.start P (l T e).left = Marks.start Q (rgt T e).left ∧
    Marks.start P (l T e).right = Marks.start Q (rgt T e).right := by
  have spec : s((l T e).left,(l T e).right) = e := labels_spec _ _ _ ne
  obtain ⟨a,b⟩ := PinMoment.same_edge T.size T.l.one T.r.one ne
  rw [← show (l T e).left = (rgt T e).left from a,← show (l T e).right = (rgt T e).right from b]
  exact ⟨h _ (Eq.mp (congrArg (fun m => (l T e).left ∈ m) spec) (Sym2.mem_mk_left ..)),h _ (by exact Eq.mp (congrArg (fun m => (l T e).right ∈ m) spec) (Sym2.mem_mk_right ..))⟩

namespace Pair
variable (u : Pair T D w A H Λ d M ε C)
include u

theorem agree (ne : ¬ e.IsDiag) :
    Marks.marked B A.ψ (l T e) ↔ Marks.marked B A.ψ (rgt T e) := by
  have m := Finset.ext_iff.mp u.flags e
  simpa only [Graph.flags,Finset.mem_filter,Finset.mem_univ,true_and,ne,not_false_eq_true] using m

theorem regular_touch (t : touching29 H e) : e ∈ regular T B w A :=
  ⟨u.left.off t,Centres.crossing (T:=T) u.left u.right u.allow t⟩

theorem estimate (ne : ¬ e.IsDiag) (h : outer H e) (a : ¬Marks.marked B A.ψ (l T e)) :
    Marks.moment 2 (l T e) (rgt T e) ≤ uniformC D ∧
    (e ∉ regular T B w A → l T e ∈ Marks.matching D P w.p) := by
  by_cases v : ∃ i ∈ e, i ∈ H.verts
  · obtain ⟨i,j,b⟩ := h
    have t := Coordinates.touch ne (fun z => b (Subgraph.mem_verts_of_mem_edge z j)) v
    have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
    exact ⟨(Centres.crossing (T:=T) u.left u.right u.allow t).trans
      ((Real.rpow_le_one_of_one_le_of_nonpos n₁ (neg_nonpos.mpr w.lower.le)).trans
        (Centres.uniformC_one D)),fun no => (no (u.regular_touch t)).elim⟩
  obtain ⟨c,r⟩ := codes ne (fun i m => u.outside i (fun z => v ⟨i,m,z⟩)) T
  obtain ⟨z,f⟩ := (u.left.data.prepared.transfer u.right.data.prepared u.allow.1 u.allow.2).shared _ _ a c r
  refine ⟨z.trans (le_max_right ..),fun nr => ?_⟩
  by_contra j
  have b := f (fun k => j k.1)
  rw [T.l.size,show -w.p.nu/5000 = -w.σ by unfold Coordinates.Range.σ LocalTestParams.chi; ring] at b
  exact nr ⟨a,b⟩

end Pair

end
end CoulombR12.ExteriorBounds
