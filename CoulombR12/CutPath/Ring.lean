import CoulombR12.CutPath.Edge

/-! Every retained edge of the path belongs to a cycle in the specified graph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open Interior (innerLaw)
open Specification (Route Seat)
open TreeVolume (project pack pre)
open Returns (Force growth growth_pos growth_one)
open CoreForce (Follows)
open KeplerVolume (clock)
open DoubleVisit (ValidPin)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move Force.go
variable {a σ d v r q B : ℝ} {w : Coordinates.Range} {F : FlowData a σ} {n : ℕ}
    {H : Full n} {a₀ : Route w H} {P : GroupSystem n} {V : Fin n → Force σ}
    {x₀ y₀ : H.verts} {j : Ed a₀.q}
    {v₁ : Times a₀.q} {y₁ : Phases (Ed a₀.q) × PhasePoint}
open Restoration (linkAt no_repeat)
open WindowTest (Ring)
open VelocityTest (code)
variable {N i l m : ℕ} {p : Sym2 (Fin n)} {u x y : a₀.J.verts} {a₁ : Ed a₀.q}

variable (d₀ : Line a₀ N)

open SimpleGraph

def without (d₀ : Line a₀ N) (i : ℕ) :=
  a₀.J.coe.deleteEdges {linkAt d₀.f i}

lemma more (h : i < d₀.len) (g : l < d₀.len) (u : l ≠ i) :
    (without d₀ i).Adj (d₀.f l) (d₀.f (l+1)) :=
  deleteEdges_adj.mpr ⟨joined d₀ g,fun t => u
    (no_repeat d₀.inj (Finset.mem_range.mpr g) (Finset.mem_range.mpr h) t)⟩

lemma travel (h : i < d₀.len) (sl : m ≤ l) (ll : l ≤ d₀.len)
    (miss : i < m ∨ l ≤ i) :
    (without d₀ i).Reachable (d₀.f m) (d₀.f l) := by
  induction l,sl using Nat.le_induction with
  | base => exact Reachable.rfl
  | succ l hl ih =>
    have a := ih (by omega) (by omega)
    exact a.trans (more d₀ h ll (by omega)).reachable

lemma ring (h : i < d₀.len) : Ring a₀.J (label a₀.q (edge d₀ i)) := by
  refine ⟨linkAt d₀.f i,Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr (joined d₀ h),?_⟩,(label_eq d₀ h).symm⟩
  have s : (without d₀ i).Adj (d₀.f 0) (d₀.f d₀.len) := by
    apply deleteEdges_adj.mpr
    refine ⟨d₀.main,?_⟩
    intro e
    exact different d₀ (edge d₀ i) ((label_eq d₀ h).trans
      (congrArg (Sym2.map (code a₀)) (show s(d₀.f 0,d₀.f d₀.len) =
        s(d₀.f i,d₀.f (i+1)) from e).symm))
  have a := travel d₀ h (Nat.zero_le i) h.le (.inr le_rfl)
  have b := travel d₀ h (show i+1 ≤ d₀.len from h) le_rfl (.inl (by omega))
  intro e
  exact isBridge_iff.mp e (a.symm.trans (s.reachable.trans b.symm))

end
end CoulombR12.CutPath
