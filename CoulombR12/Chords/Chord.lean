import CoulombR12.Chords.Book
import CoulombR12.Chords.Divide

/-! R12 l:chordfactor and eq:cancelA with the actual selected graph and both deletion modes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Chords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open SimpleGraph Reduction
open FirstEquality (retained)
open Coordinates.Range (Given Mode)
open CoulombR12.Ordering (Result Permit)
variable {J₁ : H.coe.Subgraph} {ξ : J₁.verts} {opt : Option (Sym2 J₁.verts)}
    {G : SimpleGraph H.verts}

variable (setup : Graph.Setup P) (date : 0 ≤ P.t₁) (slot : i ≤ w.g)

include setup date slot in
theorem lemma_chordfactor (s : Result w B A k i hn hc m q₀) (off : Given H m = none) :
    let f := Graph.sums B A (labels hn hc) P.t₁
    let U := Reduction.edges H \ retained H q₀.tree
    capFactor (P.N^w.ζ) f H * (∏ e ∈ U, f e) = (∏ e ∈ U, min (f e) (P.N^w.ζ)) ∧
    capFactor (P.N^w.ζ) f H * (∏ e ∈ U, f e) ≤ P.N^(w.ζ * (U.card:ℝ)) := by
  have h := high_edges slot (by linarith [setup.n₃] : 1 ≤ P.N) s le_rfl
    (fun _ a => by rw [off] at a; contradiction)
  have b (e) (_ : e ∈ H.edgeSet) :=
    (setup.total_pos B A (labels hn hc e) ⟨date,le_rfl⟩).le
  exact ⟨h.product s.sub.2 s.tree.isAcyclic (Real.rpow_pos_of_pos P.hN _) b,
    h.cost s.sub.2 s.tree.isAcyclic P.hN b⟩

include setup date slot in
theorem lemma_cancelA (permit : Permit w B A β k hn hc (.specified J₁ ξ opt))
    (s : Result w B A k i hn hc (.specified J₁ ξ opt) q₀) :
    let f := Graph.sums B A (labels hn hc) P.t₁
    let U := Reduction.edges (J₁.map H.hom)
    let S := retained H q₀.tree
    capFactor (P.N^w.ζ) f H * (∏ e ∈ Reduction.edges H \ S, f e) /
      (capFactor (P.N^w.ζ) f (J₁.map H.hom) * (∏ e ∈ U, f e)) =
      (∏ e ∈ Reduction.edges H \ (S ∪ U), min (f e) (P.N^w.ζ)) * ∏ e ∈ S ∩ U, (f e)⁻¹ := by
  have h := high_edges (G:=q₀.tree ⊔ J₁.spanningCoe) (m:=.specified J₁ ξ opt)
    (q₀:=q₀) (hn:=hn) (hc:=hc) slot (by linarith [setup.n₃] : 1 ≤ P.N) s
    (show q₀.tree ≤ q₀.tree ⊔ J₁.spanningCoe from le_sup_left) (by
      intro e a
      change opt.map (embedEdge J₁) = some e at a
      obtain ⟨f,p,rfl⟩ := Option.map_eq_some_iff.mp a
      have y := ((show Ordering.SeedInfo w B A β k hn hc J₁ opt from permit).ask f p).1
      have b : f ∈ J₁.coe.edgeSet := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp y).1
      rw [edgeSet_sup,Subgraph.edgeSet_spanningCoe,←J₁.image_coe_edgeSet_coe]
      exact .inr ⟨f,b,rfl⟩)
  obtain ⟨_,_,_,_,_,eq,_⟩ := s.info
  exact Chords.quotient (w:=Graph.sums B A (labels hn hc) P.t₁) (H:=H) (D₀:=q₀.tree) (J:=J₁)
    (ζ:=w.ζ) (N:=P.N) s.sub.2 s.tree eq P.hN
    (fun e _ => setup.total_pos B A (labels hn hc e) ⟨date,le_rfl⟩) h

end
end CoulombR12.Chords
