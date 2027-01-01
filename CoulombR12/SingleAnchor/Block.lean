import CoulombR12.SingleAnchor.Limit

/-! The estimate for a paired measurement uses no common pin time or common block anchor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingleAnchor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate R Rp width width_nn)
open Passages Passages.Angles
open Centres (rgt)
open Restore
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L M₁ : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
    {cal : Calibration B}

open Coordinates.Range (Scene Order Branch)
open Restoration (phase_nn fraction)
variable {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n} {V : Set H.verts}
    {x y z : H.verts} {c : Scene H} {ε K η β χ : ℝ}
    (g : Duo w cal A Λ M K d D Z η k b c T V)
    (large : 3 ≤ width D n)
    (h : x ∈ ({y,z} : Set H.verts))
    (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related)
open Volume (paired tagged Realizes)
open Reduction.Blocks (embedEdge)
open FirstEquality (power)
attribute [local instance high] Replay.liveEq
variable {F : FlowData a σ} {cal₀ : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L₁ : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    (r₀ : Measured.Ready F w cal₀ A Λ d M ε D Z v 2 k b n J₁)
    (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₁ 0 a₀.F a₀.S P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₂ 0 a₀.F a₀.S Q)
    (a₁ : Related a₀.turn a₀.origin ∅ v₁
      (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) (boxScaleP0 n v) P y₁)
    (a₂ : Related a₀.turn a₀.origin ∅ v₂
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) (boxScaleP0 n v) Q y₂)
variable (lim : Limit F w cal₀ A Λ d M ε D Z v χ n)

def scale (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (x y : H.verts) :=
  (labels hn hc s(x.val,y.val)).initialScale

def span (F : FlowData a σ) (w : Coordinates.Range) (Z : ℝ) (k b : ℕ) (n : ℕ) (χ : ℝ) :=
  finalCost w F.base Z k (buffer w b) 0 4 * boxScaleP0 n χ

include lim r₀ in
lemma other (h : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (f : Marks.marked F.base A.ψ (labels hn hc s(i₀,j₀))) (ne : i₀ ≠ j₀) :
    untouched w F.base A.A χ P i₀ {j₀} := by
  intro j h₁ h₂
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (Successive.except_one h f r₀.regular.reg ne _ h₁ h₂).trans
    (Real.rpow_le_rpow_of_exponent_le nn lim.base)

include lim r₀ r₁ r₂ in
theorem block_ordered (f : a₀.q.order.R.Adj x y)
    (ord : scale P hn hc x y ≤ scale Q hn hc' x y)
    (ix : err P Q x 0 ≤ 4*Restoration.R χ n) (iy : err P Q y 0 ≤ 4*Restoration.R χ n) :
    keeps P Q ({x,y} : Set H.verts) (span F w Z k b n χ) := by
  obtain ⟨_,_,_,h,t⟩ := r₁.pay
  obtain ⟨_,_,_,h',t'⟩ := r₂.pay
  have g := assemble_on (stronger r₀ lim) h h' t t' (V:=∅)
    ⟨fun _ h => h.elim,fun _ h => h.elim⟩
  have ne : x.val ≠ y.val := fun e => f.ne (Subtype.ext e)
  have d := g.pairs x y f
  have d' := g.pairs y x f.symm
  exact ordered g lim.large r₀.scales r₀.regular.data.scale r₀.M₁ r₀.small f
    (remainder g ne (other r₀ lim h d.1.1 ne) (other r₀ lim h' d.2.1 ne))
    (remainder g ne.symm (other r₀ lim h d'.1.1 ne.symm) (other r₀ lim h' d'.2.1 ne.symm))
    ord ix iy

end
end CoulombR12.SingleAnchor
