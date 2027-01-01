import CoulombR12.Chords.Draws

/-! Identify the graph inverse of the internal tree in labelled coordinates. -/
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
open FirstEquality (omitted project_times mem_label)
open TreeVolume (Ed Times label project)
open CoulombR12.Passages.Graph (sums)
variable {μ : Sym2 (Fin n) → Measure ℝ} {E : Set (Pins.Times n)} {R : Set (Times q₀)}
    {l : ℕ} {f : Sym2 (Fin n) → LocalEdge P} {a₀ : ℕ → ℝ}
    (sch : Dates.Schedule cal A w.p d M P)

def inside (q₀ : Branch H) (J₁ : H.coe.Subgraph) :=
  Finset.univ.filter (fun e : Ed q₀ => label q₀ e ∈ (J₁.map H.hom).edgeSet)

lemma inside_mem (j : Ed q₀) : j ∈ inside q₀ J₁ ↔ j.val ∈ J₁.edgeSet := by
  simp only [inside,Finset.mem_filter,Finset.mem_univ,true_and,Subgraph.edgeSet_map]
  change embedEdge H j.val ∈ embedEdge H '' J₁.edgeSet ↔ _
  exact ⟨fun ⟨f,h,e⟩ => (embed_inj H e) ▸ h,fun h => ⟨j.val,h,rfl⟩⟩

lemma inside_image (q₀ : Branch H) (J₁ : H.coe.Subgraph) :
    (inside q₀ J₁).image (label q₀) = retained H q₀.tree ∩ Reduction.edges (J₁.map H.hom) := by
  ext e
  simp only [Finset.mem_image,inside,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_inter,FirstEquality.mem_retained,Set.mem_range,Reduction.edges,Set.Finite.mem_toFinset]
  exact ⟨fun ⟨a,b,r⟩ => ⟨⟨a,r⟩,r ▸ b⟩,fun ⟨⟨a,r⟩,b⟩ => ⟨a,r.symm ▸ b,r⟩⟩

include sch in
lemma inverse_eq (q₀ : Branch H) (J₁ : H.coe.Subgraph) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Restriction.inverse B A q₀ (inside q₀ J₁) hn hc =
      ENNReal.ofReal (∏ e ∈ retained H q₀.tree ∩ Reduction.edges (J₁.map H.hom),
        (sums B A (labels hn hc) P.t₁ e)⁻¹) := by
  rw [←inside_image,Finset.prod_image (TreeVolume.label_injective _).injOn]
  unfold sums
  rw [ENNReal.ofReal_prod_of_nonneg (fun e _ =>
    (inv_pos.mpr (sch.setup.total_pos B A (labels hn hc (label q₀ e)) ⟨sch.date.le,le_rfl⟩)).le)]
  rfl

end
end CoulombR12.Chords
