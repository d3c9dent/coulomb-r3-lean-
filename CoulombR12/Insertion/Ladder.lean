import CoulombR12.Insertion.Move
import CoulombR12.Insertion.Reference
import CoulombR12.Insertion.Optional

/-! Reverse the recorded batches without assigning any counter step to the optional removal. -/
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

structure Ladder (T : Twin P Q) (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (k r : ℕ) (M K d₀ : ℝ) (H : Full n)
    (S : Set (Sym2 (Fin n))) (t : Pins.Times n) (L : Layout H.verts)
    (R F : SimpleGraph H.verts) (W : CoordPowers z) (g δ : ℝ) : Prop where
  size : z = w.J
  lo : ∀ i : Fin z, W.a i = Scales.lo w r i
  hi : ∀ i : Fin z, W.b i = Scales.hi w r i
  bands : Bands W (Scales.params w r) A.A w.σ g n δ
  estimates : Inputs T w cal A Λ k r M K d₀ H S t
  extra : Extra w cal A r δ n
  wire : Wires T B A H F R L t
  rooted : ∃ d, L.Rooted R d
  fit : L.Fits (duration P Q)

variable (u : Ladder T w cal A Λ k r M K d₀ H S t L R F W g δ)
include u

lemma Ladder.start_at (hi : i < z) (h2 : h ≤ 2)
    (old : Ordered T H.verts L J (h * cap W (i+1) n) X) :
    Ordered T H.verts L J (start (Scales.lo w r i) n) X := by
  have a := u.bands.next i hi
  rw [u.lo] at a
  exact old.mono ((mul_le_mul_of_nonneg_right h2 (u.bands.cap_nn _)).trans a) le_rfl

lemma Ladder.finish_at (hi : i < z) (h1 : 1 ≤ h)
    (old : Ordered T H.verts L J (finish (Scales.hi w r i) n) X) :
    Ordered T H.verts L J (h * cap W i n) X := by
  apply old.mono _ le_rfl
  apply le_trans _ (le_mul_of_one_le_left (u.bands.cap_nn _) h1)
  rw [cap,level,dite_eq_left hi,u.hi]; exact le_rfl

lemma Ladder.room (hi : i < z) :
    Slot A.A (Scales.lo w r i) (Scales.hi w r i) w.σ g n δ := by
  have f := u.bands.atSlot ⟨i,hi⟩
  rwa [u.lo,u.hi] at f

theorem Ladder.reinsert
    (lft : Book L R (Ordering.price w B A k r H F T.size T.l.one) Z i l j)
    (rgt : Book L R (Ordering.price w B A k r H F T.size T.r.one) Z i l j)
    (bound : j ≤ z) (cl : Anchored L l) (tm : Timed H F l S)
    (mem : covered l ⊆ edges H.coe) (cnt : ((covered l).card:ℝ) ≤ g)
    (dis : Disjoint (edges R) (covered l ∪ Z))
    (h1 : 1 ≤ h) (h2 : h ≤ 2)
    (old : Ordered T H.verts L (edges R ∪ Z) (h * cap W j n) X) :
    Ordered T H.verts L (edges R ∪ (covered l ∪ Z))
      (h * cap W i n) (l.length*δ+X) := by
  induction lft with
  | nil => simpa using old
  | @cons i j s l e dd a ih =>
    cases rgt with
    | cons e' _ a' =>
      have q := a.length
      have hi : i < z := by omega
      rw [covered_cons,Finset.union_assoc,Finset.disjoint_union_right] at dis
      rw [covered_cons] at mem cnt
      have c : (s.edges.card:ℝ) ≤ g :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)).trans cnt
      have c' : ((covered l).card:ℝ) ≤ g :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)).trans cnt
      have b' := ih a' bound cl.tail (fun _ h => tm _ (List.mem_cons_of_mem _ h))
        (Finset.subset_union_right.trans mem) c' dis.2 old
      obtain ⟨d,o⟩ := u.rooted
      have r := insert_step u.estimates (by rw [←u.size]; exact hi) u.wire o u.fit (u.room hi) e e'
        (by rintro _ _ rfl; exact cl _ _ (List.mem_cons_self ..))
        (by rintro _ rfl; exact tm _ (List.mem_cons_self ..)) c (Finset.subset_union_left.trans mem)
        dis.2 (Finset.disjoint_union_right.mpr ⟨dis.1.symm,dd⟩) (u.start_at hi h2 b')
      rw [covered_cons,Finset.union_assoc,Finset.union_left_comm (edges R) s.edges,
        List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ δ,add_assoc δ]
      exact u.finish_at hi h1 r

end
end CoulombR12.Insertion
