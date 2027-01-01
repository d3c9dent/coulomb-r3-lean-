import CoulombR12.Cuts.Cost

/-! Simultaneous cuts. Unmarked boundary interactions are controlled by their two graph weights. Marked ones use the common speed floor. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Cuts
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

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

def Crossing (T : Twin P Q) (B : VlasovBackground) (A : Graph.Settings)
    (H : Full n) (U : Set (Sym2 (Fin n))) (x y : H.verts) (q : ℝ) :=
  Light T B A H (exponent A) s(x,y) ∨
    s(x.val,y.val) ∈ U ∧ q ≤ (Centres.l T s(x.val,y.val)).initialScale ∧
      q ≤ (Centres.rgt T s(x.val,y.val)).initialScale

structure Retained (T : Twin P Q) (B : VlasovBackground) (A : Graph.Settings)
    (c : Scene H) (V : Set H.verts) (q : ℝ) : Prop where
  agree : Restore.fixed P Q c V
  cut : ∀ x ∈ V, ∀ y ∉ V, c.forest.Adj x y →
    Crossing T B A H c.distinguished x y q
  special : ∀ x ∈ V, ∀ y ∉ V, c.π.middle = some s(x,y) →
    Light T B A H (exponent A) s(x,y)

theorem side (u : Duo w cal A Λ M K d D Z (exponent A) k b c T V)
    (h : ExteriorBounds.Thresh cal w A n)
    (m : ∀ j ∈ H.edgeSet, j ∈ c.distinguished →
      Marks.marked B A.ψ (Centres.l T j) ∧ Marks.marked B A.ψ (Centres.rgt T j))
    (e : Retained T B A c V q₁) (p : 0 < q₁) :
    Side T B A c V (exponent A) (impulse cal A n q₁) := by
  refine ⟨?_,e.agree,?_,fun x i y j a => Or.inl (e.special x i y j a)⟩
  · unfold impulse Restore.allowance Passages.radius
    positivity [cal.pos2]
  intro x i y j a
  rcases e.cut x i y j a with f|⟨t,l,l'⟩
  · exact Or.inl f
  have k : H.Adj x y := u.inc a
  obtain ⟨z,z'⟩ := m s(x.val,y.val) k t
  exact Or.inr ⟨z,amount T u.inp.first.data u.inp.second.data u.inp.first.tiny h k.ne p z z' l l'⟩

lemma coarse (a : Dates.Ready cal A w.p Λ d M P)
    (b : Dates.Ready cal A w.p Λ d M Q)
    (T : Twin P Q) (j : s(x.val,y.val) ∈ U) :
    Crossing T B A H U x y ((n:ℝ)^(-(1/3:ℝ))) := by
  refine Or.inr ⟨j,?_,?_⟩
  · rw [← T.l.size]
    exact a.floor _
  rw [← T.r.size]
  exact b.floor _

end
end CoulombR12.Cuts
