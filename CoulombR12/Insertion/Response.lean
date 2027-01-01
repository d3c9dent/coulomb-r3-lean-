import CoulombR12.Insertion.Ladder

/-! R12, eq:respbefore. Internal removals, the optional insertion, and exterior removals share one determinant budget. -/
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

variable {o : Bool}
  (u : Ladder T w cal A Λ k r M K d₀ H S t L R F W g δ)
  (om : Omitted H R π g z)
  (conv : Convention L F π S)
  (lft : Ledger L R π (Ordering.price w B A k r H F T.size T.l.one))
  (rgt : Ledger L R π (Ordering.price w B A k r H F T.size T.r.one))
  (left : Chosen B A w H π T.size T.l.one o) (right : Chosen B A w H π T.size T.r.one o)
  (ref : L.Bound T.ha (T.ref R) (cap W π.count n))
include u om conv lft rgt ref

lemma inner :
    Ordered T H.verts L (edges R ∪ covered π.inside)
      (cap W π.outside.length n) (π.inside.length*δ) := by
  obtain ⟨d,o⟩ := u.rooted
  have a : Ordered T H.verts L (edges R ∪ ∅) (1 * cap W π.count n) 0 := by
    rw [Finset.union_empty,one_mul]
    refine ⟨ref,?_⟩
    rw [neg_zero,Real.exp_zero]
    exact (T.ref_det o u.fit).ge
  have dis := om.reg.mono_right π.right
  simpa using u.reinsert lft.inner rgt.inner om.len conv.inside conv.inTime
    (π.right.trans om.sub) ((Nat.cast_le.mpr (Finset.card_le_card π.right)).trans om.size)
    (by simpa using dis) le_rfl (by norm_num) a

include left right

lemma with_extra (dd : 0 < δ) :
    Ordered T H.verts L (edges R ∪ π.core)
      (2 * cap W π.outside.length n) (δ+π.inside.length*δ) := by
  have a := inner u om conv lft rgt ref
  have b : π.outside.length ≤ z := le_trans (Nat.le_add_right ..) om.len
  have pos := u.bands.cap_nn π.outside.length
  have two : cap W π.outside.length n ≤ 2*cap W π.outside.length n := by linarith
  unfold Plan.core
  cases m : π.middle with
  | none =>
    simpa using a.mono two (le_add_of_nonneg_left dd.le)
  | some e =>
    have n : e ∉ edges R := fun he => Finset.disjoint_left.mp om.reg he (π.mid m)
    have no : e ∉ edges R ∪ covered π.inside :=
      fun he => (Finset.mem_union.mp he).elim n (om.pre e m)
    rw [Option.toFinset_some, Finset.union_left_comm]
    exact prescribed u.estimates u.extra (om.sub (π.mid m)) (left _ m) (right _ m) a u.fit no pos
      (two.trans (u.bands.top _ b))

theorem respbefore (dd : 0 < δ) :
    Ordered T H.verts L (edges R ∪ π.omitted) ((n:ℝ)^((Scales.params w r).chi/1000)) (((z:ℝ)+1)*δ) := by
  have a := with_extra u om conv lft rgt left right ref dd
  have b : π.outside.length ≤ z := le_trans (Nat.le_add_right ..) om.len
  have q := u.reinsert lft.outer rgt.outer b conv.outside conv.outTime
    (π.left.trans om.sub) ((Nat.cast_le.mpr (Finset.card_le_card π.left)).trans om.size)
    om.reg (by norm_num) le_rfl a
  refine q.mono (u.bands.top 0 (Nat.zero_le _)) ?_
  have hh : (π.outside.length:ℝ) + π.inside.length ≤ z := by
    exact_mod_cast (show π.outside.length + π.inside.length ≤ z from om.len)
  linarith only [mul_le_mul_of_nonneg_right hh dd.le]

end
end CoulombR12.Insertion
