import CoulombR12.Moments.Extra
import CoulombR12.Insertion.Inputs
import CoulombR3.Section3.CoordinatesFinal

/-! All nonpaired edges use their actual allowed pins. Only the angular matching requires a common discrete flag. -/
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

variable (u : Inputs T w cal A Λ k r M K d₀ H S t)

variable {O U₀ S₀ : Finset (Sym2 H.verts)} {ρ : ℝ} {R' : Exterior.Rules (Fin n)}

structure Nonpair (T : Twin P Q) (w : Coordinates.Range) (B : VlasovBackground)
    (A : Graph.Settings) (r : ℕ) (d₀ M : ℝ) (H : Full n) (L : Layout H.verts)
    (t : Pins.Times n) (J : Finset (Sym2 H.verts)) : Prop where
  mem : J ⊆ edges H.coe
  row : ∀ e ∈ J, Twin.Listed L t e
  left : ∀ e ∈ J, Moments.ForestDate B A w r d₀ M (edge H T.size T.l.one e) (t (embedEdge H e))
  right : ∀ e ∈ J, Moments.ForestDate B A w r d₀ M (edge H T.size T.r.one e) (t (embedEdge H e))
  same : ∀ e ∈ J, Moments.matched B A (Scales.params w r) (edge H T.size T.l.one e) ↔
      Moments.matched B A (Scales.params w r) (edge H T.size T.r.one e)

def constant (cal : Calibration B) (M : ℝ) := 4*Moments.constant cal M
lemma constant_nn (cal : Calibration B) (hm : 1 ≤ M) : 0 ≤ constant cal M := by
  unfold constant Moments.constant Moments.coeff
  positivity [cal.cp,cal.tp,cal.pos3,show 0 < M by linarith]

lemma match_exclusive (lane : Moments.Lane cal A w Λ d₀ M r P) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (mem : J ⊆ edges H.coe) (m : ∀ e ∈ J, Moments.matched B A (Scales.params w r) (edge H hn hc e)) :
    Exclusive J := by
  have spec (i : H.verts) (e) (h : e ∈ J) (a : i ∈ e) :
      s((edge H hn hc e).left,(edge H hn hc e).right) = embedEdge H e ∧
      (i.val = (edge H hn hc e).left ∨ i.val = (edge H hn hc e).right) := by
    have nd : ¬(embedEdge H e).IsDiag := by
      induction e using Sym2.inductionOn with
      | _ i j => exact (Sym2.mk_isDiag_iff).not.mpr (Twin.distinct (embedded (mem h)))
    have eq := labels_spec hn hc (embedEdge H e) nd
    refine ⟨eq,Sym2.mem_iff.mp ?_⟩
    rw [show s((edge H hn hc e).left,(edge H hn hc e).right) = _ from eq]
    exact Sym2.mem_map.mpr ⟨i,a,rfl⟩
  intro i e h a f j b
  obtain ⟨eq,x⟩ := spec i e h a
  obtain ⟨eq',y⟩ := spec i f j b
  by_contra ne
  apply lane.matching _ (m _ h) _ (m _ j)
  refine ⟨fun u => ne (embed_inj H (by rw [← eq,← eq',u])),?_⟩
  rcases x with x|x <;> rcases y with y|y <;> grind

variable (np : Nonpair T w B A r d₀ M H L t J)
include u np

theorem nonpair_off (fit : L.Fits (duration P Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    (dyn : Dynamic D) (y : L.Bound T.ha D Y)
    (sub : O ⊆ J) (h : ∀ e ∈ O, ¬ Moments.matched B A (Scales.params w r) (edge H T.size T.l.one e)) :
    L.Cost T.ha D (T.pile O) 0 (O.card * thin (Scales.params w r) n) Y := by
  have q (e) (a : e ∈ O) : L.Cost T.ha D (T.term e) 0 (thin (Scales.params w r) n) Y :=
    Twin.listed_bill y (embedded (np.mem (sub a))) fit reg dyn (np.row _ (sub a))
      ((Moments.extended u.first u.second T.size T.l.one T.r.one (embedEdge H e)
        (np.left _ (sub a)) (np.right _ (sub a)) (np.same _ (sub a))).1 (h _ a))
  simpa only [Twin.pile,Finset.sum_const_zero,Finset.sum_const,nsmul_eq_mul,mul_zero] using
    Layout.Cost.sum O T.term (fun _ => 0) (fun _ => thin (Scales.params w r) n) q

theorem nonpair_on (i j : H.verts) (h : s(i,j) ∈ J)
    (m : Moments.matched B A (Scales.params w r) (edge H T.size T.l.one s(i,j))) :
    ∃ s, L.Link i j s ∧ Near T (Scales.params w r) i j s (constant cal M)
      (D₀ (Scales.params w r) n) ((n:ℝ)^(-(Scales.params w r).nu)) := by
  have mem := embedded (np.mem h)
  obtain ⟨a,b,g⟩ := (Moments.extended u.first u.second T.size T.l.one T.r.one (embedEdge H s(i,j))
    (np.left _ h) (np.right _ h) (np.same _ h)).2 m
  refine ⟨_,np.row _ h i j rfl,fun e => Twin.distinct mem (congrArg Subtype.val e),a,b,?_⟩
  exact (neighbors_integral T (embedEdge H s(i,j))
    (W:=PinMoment.window (Scales.params w r) n (duration P Q)
      (pin (t (embedEdge H s(i,j))))) inter_subset_left).trans_le g

end
end CoulombR12.Insertion
