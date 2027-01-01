import CoulombR12.Restore.Stages

/-! After all deletions, at most one neighbouring force remains on a retained row. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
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

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

open Restoration (width width_nn)
def rowFee (w : Coordinates.Range) (η v Y D L N : ℝ) :=
  4*restFee w η N (width D N) + width D N * (unitCost η v Y N + L)

lemma row_nn (w : Coordinates.Range) (η v : ℝ) (a : 0 ≤ Y) (dp : 0 < D)
    (n₁ : 1 < (n:ℝ)) (b₀ : 0 ≤ L) : 0 ≤ rowFee w η v Y D L n := by
  have x := width_nn dp n₁
  have y := Restoration.unit_nn η v a n
  unfold rowFee restFee R
  positivity

namespace Duo
variable (g : Duo w cal A Λ M K d D Z η k b c T V)
include g

lemma count (x : H.verts) : ((row H x.val).card:ℝ) ≤ width D n :=
  (Nat.cast_le.mpr (count_row H x.val)).trans g.size

lemma base (x : H.verts) (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖resid B P Q x.val s u - (∑ j ∈ row H x.val, ∫ r in s..u, kick P Q x.val j r)‖ ≤
    4*restFee w η n (width D n) := by
  refine (sub_copies g.actual g.actual' g.left g.right self_out (g.outer x) (g.outer' x)
    (w.hβγ.trans g.small).le g.hn1.le hs hu).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold restFee
  exact mul_le_mul_of_nonneg_right (by linarith only [g.count x]) (Rp η T.l.positive).le

lemma partial_row {S : Finset (Fin n)} (a : 0 ≤ Y) (h : keeps P Q V Y)
    (b₀ : Side T B A c V η L) (i : x ∈ V)
    (sub : S ⊆ row H x.val) (no : ∀ y ∈ V, y.val ∈ S → ¬ Live c x y)
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖∑ j ∈ S, ∫ r in s..u, kick P Q x.val j r‖ ≤
      width D n * (unitCost η (band w c.slot) Y n + L) := by
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun j hj => ?_)).trans
    (show S.card • (unitCost η (band w c.slot) Y n + L) ≤ _ from ?_)
  swap
  · have m := in_row.mp (sub hj)
    exact g.cheap (y:=⟨j,m.snd_mem⟩) a h b₀ i m (fun hy => no _ hy hj) s hs u hu
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card sub)).trans (g.count x))
    (add_nonneg (Restoration.unit_nn _ _ a n) b₀.nn)

lemma solo (a : 0 ≤ Y) (h : keeps P Q V Y) (b₀ : Side T B A c V η L) (i : x ∈ V)
    (empty : ∀ y ∈ V, ¬ Live c x y) :
    residual B P Q x.val (rowFee w η (band w c.slot) Y D L n) := by
  intro s hs u hu
  exact (norm_le_norm_sub_add ..).trans (add_le_add (g.base x hs hu)
    (g.partial_row a h b₀ i (Finset.Subset.refl _) (fun y hy _ => empty y hy) hs hu))

lemma alone (a : 0 ≤ Y) (h : keeps P Q V Y) (b₀ : Side T B A c V η L) (i : x ∈ V)
    (r : Live c x y) :
    isolated B P Q x.val y.val (rowFee w η (band w c.slot) Y D L n) := by
  intro s hs u hu
  have m : y.val ∈ row H x.val := in_row.mpr (g.inc r.1)
  have z := g.base x hs hu
  rw [← Finset.sum_erase_add _ _ m] at z
  have p := g.partial_row a h b₀ i (Finset.erase_subset y.val _) (fun _ _ hj f =>
    (Finset.mem_erase.mp hj).1 (congrArg Subtype.val (g.unique f r))) hs hu
  rw [add_comm,← sub_sub] at z
  exact (norm_le_norm_sub_add ..).trans (add_le_add z p)

end Duo

end
end CoulombR12.Restore
