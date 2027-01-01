import CoulombR12.Restore.Row

/-! Every retained vertex now has a bound for its full primitive after subtraction of its own background field. -/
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
variable {X : ℝ}

def fee (w : Coordinates.Range) (cal : Calibration B) (r : ℕ)
    (M η D L Y N : ℝ) :=
  let m := rowFee w η (band w r) Y D L N
  max m (max (m + matchFee B (Scales.params w r) (Insertion.constant cal M) m Y N)
    (jointFee cal N (N^(-last w r)) (Extraction.level N w (r+1)) m Y))

lemma fee_nn (w : Coordinates.Range) (cal : Calibration B) (r : ℕ)
    (M η : ℝ) (dp : 0 < D) (n₁ : 1 < (n:ℝ)) (a : 0 ≤ Y) (l : 0 ≤ L) :
    0 ≤ fee w cal r M η D L Y n :=
  (row_nn w η (band w r) a dp n₁ l).trans (le_max_left ..)

namespace Duo
variable (g : Duo w cal A Λ M K d D Z η k b c T V)
include g

theorem paid (hm : 1 ≤ M) (a : 0 ≤ Y) (h : keeps P Q V Y)
    (b₀ : Side T B A c V η L) (i : x ∈ V) :
    residual B P Q x.val (fee w cal c.slot M η D L Y n) := by
  intro s hs u hu
  by_cases one : ∃ y ∈ V, Live c x y
  · obtain ⟨y,j,r⟩ := one
    have e := g.alone a h b₀ i r
    have e' := g.alone a h b₀ j (Restoration.live_symm r)
    have m : H.Adj x y := g.inc r.1
    have l := row_nn w η (band w c.slot) a g.dp g.hn1 b₀.nn
    apply le_trans _ (le_max_right ..)
    by_cases f : c.R.Adj x y
    · apply le_trans _ (le_max_right ..)
      have u₁ := g.inp.first.data
      have u₂ := g.inp.second.data
      obtain ⟨⟨tag,p⟩,tag',q⟩ := g.pairs x y f
      rw [T.l.size] at p
      rw [T.r.size] at q
      obtain ⟨v,v'⟩ := b₀.pin x i y j r.1
      exact joint (T:=T) g.cur g.fit m.ne (u₁.cert _ (u₁.marks _ tag))
        (u₂.cert _ (u₂.marks _ tag')) (by unfold Extraction.level; positivity) p q
        (Real.rpow_pos_of_pos T.l.positive _) l a (h y j) e e' (g.landing i j m) v v' s hs u hu
    apply le_trans _ (le_max_left ..)
    obtain ⟨v,v'⟩ := away b₀.pin i j r.1 f
    obtain ⟨all,tail₁⟩ := (g.moment i j r.1 f).2 r
    exact angular T g.fit (Insertion.constant_nn cal hm) l a (h x i) (h y j) m.ne
      e e' (g.stamp i j m) v v' all tail₁ s hs u hu
  exact (g.solo a h b₀ i (fun y hy z => one ⟨y,hy,z⟩) s hs u hu).trans (le_max_left ..)

end Duo

end
end CoulombR12.Restore
