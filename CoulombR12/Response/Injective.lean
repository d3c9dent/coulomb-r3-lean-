import CoulombR12.Response.Matrix

/-! Injectivity and the absolute Jacobian on fixed-measurement fibres. The prefix and the requests are existential inside the fibre. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Response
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
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}
variable {p : Scales.Tiny w ε}
    (u : Uniform p cal₀ A Λ M K d D Z k n)
    (x : Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (x' : Sample F w cal₀ A Λ β d M ε D Z H hn hc')
    (f : Record w F.base A M K d Z k b r hn hc q t ρ U Y o)
    (g : Record w F.base A M K d Z k b r hn hc' q t ρ U Y o)
    (diag : DiagonalEstimate F w cal₀ A Λ β d M ε D Z (w.variation Z k b) n)
    (outer : OutsideEstimate F w cal₀ A Λ β d M ε D Z n)

def fibre (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M K ε D Z : ℝ)
    (k b r : ℕ) (q : Order H) (t : Pins.Times n) (ρ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (o : Bool) (y : State n) :
    Set (Phases H.verts) :=
  {z | ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    history P 0 = fill y z ∧ Sample F w cal₀ A Λ β d M ε D Z H hn hc ∧
    Record w F.base A M K d Z k b r hn hc q t ρ U Y o}

include u diag outer in
theorem injective (r : ℕ) (q : Order H) (t : Pins.Times n) (ρ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (o : Bool) (y : State n) :
    Coordinates.Range.Regular (H:=H) (q.scene r t ρ U Y).L y
      (fibre F w cal₀ A Λ β d M K ε D Z k b r q t ρ U Y o y) := by
  let c := q.scene r t ρ U Y
  have hp : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) u.large)
  apply c.L.linear_reduction hp
  · rintro z ⟨P,hn,hc,a,h,_⟩
    rw [← a]
    exact h.physical.initial
  rintro z ⟨P,hn,hc,a,h,l⟩ z' ⟨Q,_,hc',a',h',l'⟩ hx hx'
  have out : ∀ i ∉ H.verts, history P 0 i = history Q 0 i := by
    intro i hi
    rw [a,a',fill_out _ _ hi,fill_out _ _ hi]
  have T := h.twin h'
  obtain ⟨fit,_,det⟩ := matrix u h h' l l' diag outer out
  exact ⟨_,T.ha,fit,by rw [← Coordinates.Range.copy_matrix (L:=c.L) T hx hx' a a']; exact det⟩

end
end CoulombR12.Response
