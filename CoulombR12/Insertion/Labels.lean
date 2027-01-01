import CoulombR12.Insertion.Inputs
import CoulombR3.Section3.CoordinatesPresent

/-! Equality outside a selected graph fixes both the slow and the return marking tests, using the actual launch points. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Insertion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open Reduction.Blocks Diagonal Orbit Coordinates Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
variable {n k i j r z : ℕ} {N X Y d₀ δ M K ε η α β σ g h b a v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
    {D : Path (duration P Q) (Op (State n))} {L : Layout H.verts}
    {F R : SimpleGraph H.verts} {d : H.verts → ℕ} {e : Sym2 H.verts}
    {E J Z : Finset (Sym2 H.verts)} {l : List (Replay.Move H.verts)}
    {π : Plan H.verts} {W : CoordPowers z}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {f : Sym2 (Fin n) → LocalEdge P} {D₁ Z₁ : ℝ} {b₁ : ℕ}
open CoulombR12.Passages.Graph (sums flags stamps)

theorem outside (T : Twin P Q) (B : VlasovBackground) (ψ : ℝ) {e : Sym2 (Fin n)}
    (ne : ¬e.IsDiag) (out : ∀ i ∈ e, history P 0 i = history Q 0 i) :
    Marks.marked B ψ (labels T.size T.l.one e) ↔ Marks.marked B ψ (labels T.size T.r.one e) := by
  let f := labels T.size T.l.one e
  let g := labels T.size T.r.one e
  obtain ⟨a,b⟩ := PinMoment.same_edge T.size T.l.one T.r.one ne
  have spec : s(f.left,f.right) = e := labels_spec T.size T.l.one e ne
  have x : Marks.start P f.left = Marks.start Q f.left := out f.left (spec ▸ Sym2.mem_mk_left ..)
  have y : Marks.start P f.right = Marks.start Q f.right := out f.right (spec ▸ Sym2.mem_mk_right ..)
  change Marks.mark B P.N ψ (Marks.start P f.left) (Marks.start P f.right) ↔
    Marks.mark B Q.N ψ (Marks.start Q g.left) (Marks.start Q g.right)
  rw [← show f.left = g.left from a,← show f.right = g.right from b,x,y,T.l.size,T.r.size]

theorem fixed_flags (T : Twin P Q) (outsideEq : ∀ i ∉ H.verts, history P 0 i = history Q 0 i)
    (left : Complete H (flags B A.ψ (labels T.size T.l.one)))
    (right : Complete H (flags B A.ψ (labels T.size T.r.one)))
    (fixed : ∀ e ∈ H.edgeSet, Marks.marked B A.ψ (labels T.size T.l.one e) ↔
      Marks.marked B A.ψ (labels T.size T.r.one e)) :
    flags B A.ψ (labels T.size T.l.one) = flags B A.ψ (labels T.size T.r.one) := by
  ext e
  by_cases h : e ∈ H.edgeSet
  · simp only [flags,Finset.mem_filter,fixed e h]
  by_cases k : ∃ i ∈ e, i ∈ H.verts
  · exact iff_of_false (fun m => h (left _ m k)) (fun m => h (right _ m k))
  simp only [flags,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_congr_right fun m => outside T B A.ψ m fun i hi => outsideEq i fun j => k ⟨i,hi,j⟩

theorem graph_size (dp : 0 < D₁)
    (sel : Extraction.selected w B A ε D₁ Z₁ P.t₁ hn f H) :
    ((edges H.coe).card:ℝ) ≤ 100*D₁*Real.log n := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨_,J,rfl,_,_,h,_⟩ := sel
  have e := (div_le_iff₀ (mul_pos dp (Real.log_pos nn))).mp (max_le_iff.mp h).1
  rw [edge_count,mul_assoc]
  exact e

theorem pair_count (sel : Extraction.selected w B A ε D₁ Z₁ P.t₁ hn f H) (r : ℕ) :
    (edges (Pruning.pairs B A w r f H)).card ≤ w.g := by
  obtain ⟨_,J,rfl,_,rk,_⟩ := sel
  let H := J.1.sub
  let E := edges (Pruning.pairs B A w r f H)
  have e : (E.image (embedEdge H) : Set (Sym2 (Fin n))) ⊆
      (H.edgeSet ∩ (flags B A.ψ f : Set (Sym2 (Fin n)))) := by
    intro i m
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp m
    have a := Pruning.mem_pairs.mp (edges_iff.mp h)
    have b := embedded (H:=H) (e:=j) (edges_iff.mpr a.1)
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using H.edgeSet_subset b,a.2.1⟩⟩
  have z := (Set.ncard_le_ncard e).trans_lt (Pins.distinguished_small J rk)
  rw [Set.ncard_coe_finset,Finset.card_image_of_injective _ (embed_inj H)] at z
  exact z.le

end
end CoulombR12.Insertion
