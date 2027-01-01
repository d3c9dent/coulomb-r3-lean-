import CoulombR12.Restore.Live
import CoulombR12.Restore.Side

/-! Light edges by impulse, prescribed deletions by secant mass, and the other unmatched pins by their first moment. -/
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

namespace Duo
variable (g : Duo w cal A Λ M K d D Z η k b c T V)
include g

lemma light (m : H.Adj x y) (a : 0 ≤ Y) (h : Light T B A H η s(x,y)) :
    mild P Q x.val y.val η (band w c.slot) Y := by
  intro s hs u hu
  have h₁ := (physical_price g.inp.first.data T.size T.l.one m.ne).trans h.1
  have h₂ := (physical_price g.inp.second.data T.size T.r.one m.ne).trans h.2
  rw [T.l.size] at h₁
  rw [T.r.size] at h₂
  have arc := uIcc_subset_Icc hs hu
  unfold Restoration.kick
  rw [intervalIntegral.integral_sub
    ((Restoration.one_cont T.l _ _).mono (arc.trans PinMoment.left)).intervalIntegrable
    ((Restoration.one_cont T.r _ _).mono (arc.trans PinMoment.right)).intervalIntegrable]
  apply (norm_sub_le ..).trans
  apply (add_le_add (ordinary_charge g.actual g.left m.ne h₁ (PinMoment.left hs) (PinMoment.left hu))
    (ordinary_charge g.actual' g.right m.ne h₂ (PinMoment.right hs) (PinMoment.right hu))).trans
  unfold unitCost
  linarith only [show 0 ≤ 8*Y*drag (band w c.slot) n by unfold drag; positivity]

lemma prescribed (a : 0 ≤ Y) (y₁ : Stays P Q x.val Y) (y₂ : Stays P Q y.val Y)
    (m : H.Adj x y) (p : c.π.middle = some s(x,y)) :
    mild P Q x.val y.val η (band w c.slot) Y := by
  refine by_mass (x:=x) (y:=y) T m.ne a y₁ y₂ ?_
  have q := Moments.removed (a:=0) g.inp.first g.inp.second g.inp.compare le_rfl
    (edge H T.size T.l.one s(x,y)) (edge H T.size T.r.one s(x,y))
  obtain ⟨o,h,h'⟩ := g.middle
  have b := h _ p
  have d₁ := h' _ p
  cases o with
  | false =>
    exact (q.2.2.1 b d₁).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le g.hn1.le (by linarith only [(room w c.slot).2.1])) (by norm_num))
  | true =>
    apply (q.2.2.2 b.1 d₁.1 b.2 d₁.2).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (g.extra c.slot g.inp.first.index) (by norm_num)

lemma minor (a : 0 ≤ Y) (h : keeps P Q V Y) (j : x ∈ V) (l : y ∈ V) (f : c.forest.Adj x y)
    (p : ¬Live c x y) (st : fixed P Q c V) :
    mild P Q x.val y.val η (band w c.slot) Y := by
  have np : ¬ c.R.Adj x y := fun r => p ⟨f,.inl r⟩
  have m : H.Adj x y := g.inc f
  exact by_moment (x:=x) (y:=y) T m.ne a _ (h x j) (h y l) (g.stamp j l m)
    (away st j l f np).1 ((g.moment j l f np).1 p)

end Duo

end
end CoulombR12.Restore
