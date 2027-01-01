import CoulombR12.Restore.Small
import CoulombR12.Restore.Chord

/-! A synchronized chord crossing a cut is bounded by its lightest cut edge. Otherwise only retained phases enter. -/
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

private lemma along_walk {p q : H.verts} (w : H.coe.Walk p q)
    (along : ∀ a b : H.verts, s(a,b) ∈ w.edges → (a ∈ V ↔ b ∈ V)) :
    ∀ z ∈ w.support, p ∈ V ↔ z ∈ V := by
  induction w with
  | nil => simp
  | @cons a b f e l ih =>
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    exact (along a b (List.mem_cons_self ..)).trans
      (ih (fun u v k => along u v (List.mem_cons_of_mem _ k)) z h)

lemma synchronized_local {S : Set (Sym2 (Fin n))} (l : loopSet H.coe I) (m : s(x,y) ∈ I)
    (i : x ∈ V) (tm : synchronized H S I s(x,y))
    (along : ∀ p q : H.verts, s(p,q) ∈ I.erase s(x,y) → (p ∈ V ↔ q ∈ V)) :
    synchronized H (onRegion S V) I s(x,y) := by
  have j := end_same l m i along
  obtain ⟨v,p,_,eq⟩ := l
  have inWalk (e : Sym2 H.verts) : e ∈ I ↔ e ∈ p.edges := by simp only [eq,List.mem_toFinset]
  have b := along_walk (V:=V) p (fun a b e => by
    by_cases d : s(a,b) = s(x,y)
    · rcases Sym2.eq_iff.mp d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [i,j]
    exact along _ _ (Finset.mem_erase.mpr ⟨d,(inWalk _).mpr e⟩))
  have hv := (b x (p.fst_mem_support_of_mem_edges ((inWalk _).mp m))).mpr i
  intro e he ne
  refine ⟨tm _ he ne,?_⟩
  induction e using Sym2.inductionOn with
  | _ a z =>
    have u := (inWalk _).mp he
    exact ⟨a,(b _ (p.fst_mem_support_of_mem_edges u)).mp hv,
      z,(b _ (p.snd_mem_support_of_mem_edges u)).mp hv,rfl⟩

namespace Duo
variable (g : Duo w cal A Λ M K d D Z η k b c T V)
include g

lemma chord (m : H.Adj x y) (a : 0 ≤ Y) (h : keeps P Q V Y)
    (b₀ : Side T B A c V η L) (i : x ∈ V)
    (j : ℕ) (hj : j < w.J)
    (l : Moments.Chord B A (Scales.lo w c.slot j) H T.size T.l.one I s(x,y))
    (l' : Moments.Chord B A (Scales.lo w c.slot j) H T.size T.r.one I s(x,y))
    (sp : spine c.forest I s(x,y)) (sz : I.card ≤ k)
    (tm : synchronized H c.req.sync I s(x,y)) :
    mild P Q x.val y.val η (band w c.slot) Y := by
  have u := g.inp
  have step := u.bounds _ u.first.index j hj
  have lim : Moments.Limits (Scales.params w c.slot) cal A k K d (Scales.lo w c.slot j) P.N := by
    rw [T.l.size]
    exact step
  by_cases small : Light T B A H η s(x,y)
  · exact g.light m a small
  have inside (p q : H.verts) (f : s(p,q) ∈ I.erase s(x,y)) (hp : p ∈ V) : q ∈ V := by
    by_contra out
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp f
    have sub : c.forest.Adj p q := sp _ mem ne
    have b := (b₀.boundary p hp q out sub).resolve_right (fun h => l.off u.first lim mem h.1)
    exact small ⟨(l.least _ mem ne).trans b.1,(l'.least _ mem ne).trans b.2⟩
  have iff₀ (p q : H.verts) (f : s(p,q) ∈ I.erase s(x,y)) : p ∈ V ↔ q ∈ V :=
    ⟨inside p q f,inside q p (by rwa [show s(q,p) = s(p,q) by rw [Sym2.eq_swap]])⟩
  have tm' := synchronized_local l.loop l.mem i tm iff₀
  have d₀ := Moments.syncmoment u.first u.second step u.left u.right l l' sz tm' tm'
  refine within_chord T a h i (end_same l.loop l.mem i iff₀) m l.loop l.mem c.t ?_
    (d₀.2.trans (Real.rpow_le_rpow_of_exponent_le g.hn1.le ?_))
  · intro p q f
    refine ⟨iff₀ _ _ f,fun hp => ?_⟩
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp f
    have sub : c.forest.Adj p q := sp _ mem ne
    have np : ¬ c.R.Adj p q := fun r => (d₀.1 _ mem).1 (g.pairs _ _ r).1.1
    exact ⟨g.stamp hp (inside p q f hp) (g.inc sub),(away b₀.pin hp (inside p q f hp) sub np).1⟩
  unfold band
  linarith only [last_le w c.slot hj,last_pos w c.slot]

end Duo

end
end CoulombR12.Restore
