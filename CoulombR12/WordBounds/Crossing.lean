import CoulombR12.ExteriorBounds.Outside

/-! Agreement of marks is needed only on the exterior edges. It follows from common exterior phases and the two crossing bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

def Crossing (H : Full n) (e : Sym2 (Fin n)) := outer H e ∧ ∃ i ∈ e, i ∈ H.verts

def Light (B : VlasovBackground) (A : Settings) (H : Full n) (ε : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) :=
  ∀ e, Crossing H e → sums B A f P.t₁ e ≤ (n:ℝ)^(2*ε)

structure Entry (w : Coordinates.Range) (D : Calibration B) (A : Settings) (Λ : Finset ℝ)
    (d M ε : ℝ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  data : Dates.Ready D A w.p Λ d M P
  edge : Light B A H ε (labels hn hc)
  look : Centres.Views B w A P
  gap : 2*ε < Graph.inflation B A.ψ

namespace Entry
variable (x : Entry w D A Λ d M ε H hn hc)
include x

theorem pay (t : Crossing H e) :
    Marks.weight (labels hn hc e) B.T A.Tbar A.A ≤ P.N^(2*ε)+P.N^(2*ε) := by
  refine (x.data.setup.physical x.data.test _).trans ?_
  have u := x.edge e t
  rw [← x.data.size] at u
  exact u.trans (le_add_of_nonneg_left (Real.rpow_nonneg P.hN.le _))

theorem off (t : Crossing H e) : ¬Marks.marked B A.ψ (labels hn hc e) := by
  intro z
  have v := (Pruning.peak_lower x.data.setup z).trans (x.edge e t)
  rw [←x.data.size] at v
  exact (Real.rpow_lt_rpow_of_exponent_lt (by linarith [x.data.setup.n₃] : 1 < P.N) x.gap).not_ge v

end Entry

structure Comparison (T : Twin P Q) (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (H : Full n) (Λ : Finset ℝ) (d M ε C : ℝ) : Prop where
  left : Entry w D A Λ d M ε H T.size T.l.one
  right : Entry w D A Λ d M ε H T.size T.r.one
  outside : ∀ i ∉ H.verts, Orbit.history P 0 i = Orbit.history Q 0 i
  price : Centres.Price D A n
  secant : Centres.Secant B w C
  allow : Allow D w A ε n
  match_set : IsMatching LocalEdge.Adj {e : LocalEdge P | Marks.marked B A.ψ e ∨ e ∈ Marks.matching D P w.p}

namespace Comparison
variable (u : Comparison T D w A H Λ d M ε C)
include u

theorem agree (ne : ¬ e.IsDiag) (h : outer H e) :
    Marks.marked B A.ψ (l T e) ↔ Marks.marked B A.ψ (rgt T e) := by
  by_cases a : ∃ v ∈ e, v ∈ H.verts
  · exact iff_of_false (u.left.off ⟨h,a⟩) (u.right.off ⟨h,a⟩)
  exact Insertion.outside T B A.ψ ne fun i m => u.outside i (fun t => a ⟨i,m,t⟩)

theorem regular_touch (t : Crossing H e) : e ∈ regular T B w A := by
  have z := (u.left.data.prepared.transfer u.right.data.prepared u.allow.1 u.allow.2).light _ _
    (u.left.off t) (u.right.off t) (u.left.pay t) (u.right.pay t)
  rw [T.l.size,show -w.p.nu/5000 = -w.σ by unfold Coordinates.Range.σ LocalTestParams.chi; ring] at z
  exact ⟨u.left.off t,z⟩

theorem estimate (ne : ¬ e.IsDiag) (h : outer H e) (a : ¬Marks.marked B A.ψ (l T e)) :
    Marks.moment 2 (l T e) (rgt T e) ≤ uniformC D ∧
    (e ∉ regular T B w A → l T e ∈ Marks.matching D P w.p) := by
  by_cases v : ∃ i ∈ e, i ∈ H.verts
  · have t : Crossing H e := ⟨h,v⟩
    have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
    exact ⟨(u.regular_touch t).2.trans
      ((Real.rpow_le_one_of_one_le_of_nonpos n₁ (neg_nonpos.mpr w.lower.le)).trans
        (Centres.uniformC_one D)),fun no => (no (u.regular_touch t)).elim⟩
  obtain ⟨c,r⟩ := codes ne (fun i m => u.outside i (fun z => v ⟨i,m,z⟩)) T
  obtain ⟨z,f⟩ := (u.left.data.prepared.transfer u.right.data.prepared u.allow.1 u.allow.2).shared _ _ a c r
  refine ⟨z.trans (le_max_right ..),fun nr => ?_⟩
  by_contra j
  have b := f (fun k => j k.1)
  rw [T.l.size,show -w.p.nu/5000 = -w.σ by unfold Coordinates.Range.σ LocalTestParams.chi; ring] at b
  exact nr ⟨a,b⟩

end Comparison

end
end CoulombR12.WordBounds
