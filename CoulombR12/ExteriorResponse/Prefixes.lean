import CoulombR12.WordBounds.Theorem

/-! Two independent selections with common phases off the vertex set and equal marks on the selected edges. Rank and crossing inequalities follow from selection. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorResponse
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
open Moments (clock spread spread_pos)
variable {C₁ : ℝ} {g : ℕ}
open WordBounds

structure SelectedPrefix (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (H : Full n) (Λ : Finset ℝ) (C₁ ε D₀ Z : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  prior : Marks.Prefix.{0} D P w.β w.γ A.A C₁ A.Tbar A.ψ Λ w.p
  chosen : Extraction.selected w B A ε D₀ Z P.t₁ hn (labels hn hc) H

def Untriggered (w : Coordinates.Range) (B : VlasovBackground) (A : Settings)
    (f : Sym2 (Fin n) → LocalEdge P) :=
  ¬ Sync.Test (· < ·) ⊤ (clock B A ∘ f) (sums B A f P.t₁) (Lag.length w)
    (P.N^(-Lag.lo w)) (P.N^(Lag.hi w)) (P.N^(-(2*Lag.lo w)))

structure Compared (T : Twin P Q) (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (H : Full n) (Λ : Finset ℝ) (C₁ ε D₀ Z : ℝ) : Prop where
  left : SelectedPrefix D w A H Λ C₁ ε D₀ Z T.size T.l.one
  right : SelectedPrefix D w A H Λ C₁ ε D₀ Z T.size T.r.one
  common : ∀ e ∈ H.edgeSet, Marks.marked B A.ψ (l T e) ↔ Marks.marked B A.ψ (rgt T e)
  outside : ∀ i ∉ H.verts, Orbit.history P 0 i = Orbit.history Q 0 i

theorem SelectedPrefix.conditions (p : SelectedPrefix D w A H Λ C₁ ε D₀ Z hn hc)
    (test : Untriggered w B A (labels hn hc)) :
    Conditions D w A Λ C₁ D₀ Z (Lag.lo w) (Lag.hi w) w.g hn (labels hn hc) :=
  ⟨p.prior,p.chosen.1,test⟩

theorem SelectedPrefix.side (s : SelectedPrefix D w A H Λ C₁ ε D₀ Z hn hc)
    (p : Scales.Tiny w ε) (tiny : w.p.nu < A.ψ/10^8)
    (bd : Insertion.Boundary w A D₀ Z ε n)
    (z : Dates.Ready D A w.p Λ d M P) :
    Centres.Side w D A Λ d M ε H hn hc := by
  have edge := bd z s.chosen
  refine ⟨z,edge,?_,Insertion.complete edge z (Response.epsilon p) tiny⟩
  obtain ⟨_,_,_,_,_,h⟩ := s.prior.data
  exact fun e _ ht => view_of_groups h.physical hn A.ap h.bulk.2.1 e ht.1 ht.2

theorem entry (s : Centres.Side w D A Λ d M ε H hn hc) (p : Scales.Tiny w ε)
    (tiny : w.p.nu < A.ψ/10^8) : Entry w D A Λ d M ε H hn hc := by
  refine ⟨s.data,?_,s.look,by linarith [Response.epsilon p,Pruning.factor_lower B A,A.pp]⟩
  rintro e ⟨⟨i,m,o⟩,j,m',v⟩
  apply s.edge.touching
  have ne : ¬e.IsDiag := by
    obtain ⟨k,rfl⟩ := Sym2.mem_iff_exists.mp m
    have t : j = i ∨ j = k := Sym2.mem_iff.mp m'
    have z : i ≠ k := by rintro rfl; exact o ((t.elim id id) ▸ v)
    simpa using z
  exact Coordinates.touch ne (fun t => o (Subgraph.mem_verts_of_mem_edge t m)) ⟨j,m',v⟩

theorem flags_eq (s : Compared T D w A H Λ C₁ ε D₀ Z)
    (p : Centres.Side w D A Λ d M ε H T.size T.l.one)
    (q : Centres.Side w D A Λ d M ε H T.size T.r.one) :
    flags B A.ψ (l T) = flags B A.ψ (rgt T) :=
  Insertion.fixed_flags T s.outside p.full q.full s.common

end
end CoulombR12.ExteriorResponse
