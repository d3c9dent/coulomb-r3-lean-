import CoulombR12.Restore.Duo

/-! The comparison can be localized to a retained set. A discarded forest edge is either inexpensive in both histories or charged directly as a marked impulse. -/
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

variable {V : Set H.verts} {L : ℝ}
def fixed (P Q : GroupSystem n) (c : Scene H) (V : Set H.verts) :=
  ∀ x ∈ V, ∀ y ∈ V, c.forest.Adj x y →
    dy P Q x.val y.val (activeTime c x y) = 0 ∧ dw P Q x.val y.val (activeTime c x y) = 0

def keeps (P Q : GroupSystem n) (V : Set H.verts) (Y : ℝ) :=
  ∀ x ∈ V, Stays P Q x.val Y

def Light (T : Twin P Q) (B : VlasovBackground) (A : Graph.Settings) (H : Full n)
    (η : ℝ) (e : Sym2 H.verts) :=
  Ordering.cost B A H T.size T.l.one e ≤ P.N^η ∧
  Ordering.cost B A H T.size T.r.one e ≤ Q.N^η

def expense (P Q : GroupSystem n) (i j : Fin n) (L : ℝ) :=
  ∀ s ∈ common P Q, ∀ t ∈ common P Q, ‖∫ u in s..t, kick P Q i j u‖ ≤ L

structure Side (T : Twin P Q) (B : VlasovBackground) (A : Graph.Settings)
    (c : Scene H) (V : Set H.verts) (η L : ℝ) : Prop where
  nn : 0 ≤ L
  pin : fixed P Q c V
  boundary : ∀ x ∈ V, ∀ y ∉ V, c.forest.Adj x y →
    Light T B A H η s(x,y) ∨
    Marks.marked B A.ψ (edge H T.size T.l.one s(x,y)) ∧ expense P Q x.val y.val L
  outside : ∀ x ∈ V, ∀ y ∉ V, c.π.middle = some s(x,y) →
    Light T B A H η s(x,y) ∨ expense P Q x.val y.val L

theorem whole (T : Twin P Q) (B : VlasovBackground) (A : Graph.Settings) (η : ℝ)
    (h : Pinned P Q c) : Side T B A c univ η 0 :=
  ⟨le_rfl,fun x _ y _ => h x y,fun _ _ _ h => (h trivial).elim,fun _ _ _ h => (h trivial).elim⟩

lemma away (h : fixed P Q c V) (i : x ∈ V) (j : y ∈ V)
    (m : c.forest.Adj x y) (r : ¬ c.R.Adj x y) :
    dy P Q x.val y.val (pin (c.t s(x.val,y.val))) = 0 ∧
    dw P Q x.val y.val (pin (c.t s(x.val,y.val))) = 0 := by
  simpa only [activeTime,ite_eq_right r] using h x i y j m

lemma end_same (l : loopSet H.coe I) (m : s(x,y) ∈ I) (i : x ∈ V)
    (along : ∀ p q : H.verts, s(p,q) ∈ I.erase s(x,y) → (p ∈ V ↔ q ∈ V)) : y ∈ V := by
  by_contra j
  let f (p : H.verts) : ℝ := if p ∈ V then 1 else 0
  have b := loop_sum l m f (fun _ => (0:ℝ)) (fun _ => le_rfl) (fun p q h => by
    simp [f,along p q (by simpa using h)])
  norm_num [f,i,j] at b


end
end CoulombR12.Restore
