import CoulombR12.FixedCoordinates.Matrix

/-! The actual coordinate domain and its fixed-time smooth Jacobian. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.FixedCoordinates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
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
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {q : Order H} {p : Scales.Tiny w ε}
open Response
open ExteriorResponse (SelectedPrefix Untriggered Compared)
open Centres (l rgt)
set_option maxRecDepth 4096

/-- Initial phases with a witness. The exterior phases, graph, markings,
ordering, times, root anchors and pair orientations are held fixed.
No first-equality time or derivative of a witness is used. -/
def domain (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b r : ℕ) (q : Order H)
    (t : Pins.Times n) (ρ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts))
    (o : Bool) (y : State n) : Set (Phases H.verts) :=
  {z | ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    history P 0 = fill y z ∧ Prefix w cal A Λ β ε D Z r H hn hc ∧
    Untriggered w B A (labels hn hc) ∧
    Record w B A M (Outer.constant cal A M) d Z k b r hn hc q t ρ U Y o}

def Ready (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (Λ : Finset ℝ)
    (β d M : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n}, Marks.Prefix.{0} cal P w.β w.γ A.A β A.Tbar A.ψ Λ w.p →
    Dates.Ready cal A w.p Λ d M P

theorem regular (u : Response.Uniform p cal A Λ M (Outer.constant cal A M) d D Z k n)
    (read : Ready w cal A Λ β d M n) (z : Estimates w cal A Λ β ε D Z k b n)
    (r : ℕ) (q : Order H) (t : Pins.Times n) (ρ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (o : Bool) (y : State n) :
    Coordinates.Range.Regular (H:=H) (q.scene r t ρ U Y).L y
      (domain w cal A Λ β d M ε D Z k b r q t ρ U Y o y) := by
  let c := q.scene r t ρ U Y
  have hp : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) u.large)
  apply c.L.linear_reduction hp
  · rintro z ⟨P,hn,hc,a,h,_⟩
    rw [← a]
    have w₀ : Prepared w cal A Λ β d M ε D Z r H hn hc := ⟨h,read h.input.prior⟩
    exact w₀.physical.initial
  rintro z₁ ⟨P,hn,hc,a,h,l,b₁⟩ z' ⟨Q,_,hc',a',h',l',b₂⟩ hx hx'
  have out : ∀ i ∉ H.verts, history P 0 i = history Q 0 i := by
    intro i hi
    rw [a,a',fill_out _ _ hi,fill_out _ _ hi]
  have x : Prepared w cal A Λ β d M ε D Z r H hn hc := ⟨h,read h.input.prior⟩
  have x' : Prepared w cal A Λ β d M ε D Z r H hn hc' := ⟨h',read h'.input.prior⟩
  have T := x.twin x'
  obtain ⟨fit,_,det⟩ := matrix u x x' b₁ b₂ z l l' out
  exact ⟨_,T.ha,fit,by rw [← Coordinates.Range.copy_matrix (L:=c.L) T hx hx' a a']; exact det⟩

end
end CoulombR12.FixedCoordinates
