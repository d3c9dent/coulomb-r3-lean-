import CoulombR12.VelocityPath.Path
import CoulombR12.VelocityPath.Shift

/-! Propagate the initial error along the fixed prefix of the path. The last vertex is controlled by the approach itself. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

open Interior
open Measured (Data Ready anchor times points)
open Seeds (internal graphOf)
open Restoration (linkAt no_repeat)
variable {r C : ℝ} {l : ℕ}


variable {γ : Orientation a₀.q} {S : Finset (Ed a₀.q)} {p : PhasePoint}
    {g₁ g₂ : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (cut : a₀.cut = none)
    (d₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (d₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')

    (sm₁ : ∀ u ∈ a₀.J.verts, Smooth F w P u.val r)
    (sm₂ : ∀ u ∈ a₀.J.verts, Smooth F w Q u.val r)
    (same : ∀ i ∈ internal a₀, v₁ i = v₂ i)
    (fixed : ∀ i ∈ internal a₀, i ≠ j → y₁.1 i = y₂.1 i)
    (small : boxScaleP0 n v ≤ r)
    (last : Last a₀ x y z j l)
    (hx : x ∈ a₀.J.verts) (hy : y ∈ a₀.J.verts)
    (p₁ : p ∈ closedBall (history P 0 x) (boxScaleP0 n v))
    (p₂ : p ∈ closedBall (history Q 0 x) (boxScaleP0 n v))
    (c₁ : dist (history P 0 x) (history P 0 y) ≤ radius F w*r)
    (c₂ : dist (history Q 0 x) (history Q 0 y) ≤ radius F w*r)


include d₁ d₂ sm₁ sm₂ same fixed small in
lemma advance (pr : Proper a₀.q.order)
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    {u t : H.verts} (a : u ∈ a₀.J.verts) (b : t ∈ a₀.J.verts)
    (e : a₀.q.tree.Adj u t) (ne : s(u,t) ≠ j.val)
    (c : gap P Q 0 u ≤ C*r) :
    gap P Q 0 t ≤ lift F w C*r := by
  let f : Ed a₀.q := ⟨s(u,t),e⟩
  have m := (Chords.inside_mem f).mpr (a₀.held.internal a b e)
  have mv : Moved a₀ v₁ v₂ := fun i h v => (v (same i h)).elim
  obtain ⟨h,q,_⟩ := Interior.translate d₁.real d₂.real pr mv d₁.rel d₂.rel r₀ a b e
    ⟨same f m,fixed f m (fun y => ne (congrArg Subtype.val y))⟩
  have time := PinMoment.left h
  exact across (sm₁ _ a) (sm₂ _ a) (sm₁ _ b) (sm₂ _ b)
    ⟨time.1,time.2.trans d₁.real.ends⟩ time (PinMoment.right h) c
    (q.trans (mul_le_mul_of_nonneg_left small (by norm_num)))

include small p₁ p₂ in
lemma first : gap P Q 0 x ≤ 2*r := by
  have a := (mem_closedBall.mp p₁).trans small
  have b := (mem_closedBall.mp p₂).trans small
  rw [_root_.dist_comm] at a
  rw [two_mul]
  exact (dist_triangle _ p _).trans (add_le_add a b)

include d₁ d₂ sm₁ sm₂ same fixed small last r₀ pr p₁ p₂ in
lemma previous :
    gap P Q 0 z ≤ step F w l*r := by
  obtain ⟨i,h,q⟩ := last.2.2.2
    (fun i u => gap P Q 0 u ≤ step F w i*r)
    (first small p₁ p₂) (fun u t a b e ne _ c =>
      advance d₁ d₂ sm₁ sm₂ same fixed small pr r₀ a b e ne c)
  have rn : 0 ≤ r := (dist_nonneg.trans (mem_closedBall.mp p₁)).trans small
  exact q.trans (mul_le_mul_of_nonneg_right (step_mono F w h) rn)

include small p₁ p₂ c₁ c₂ in
lemma other : gap P Q 0 y ≤ (2+2*radius F w)*r := by
  have t := first small p₁ p₂
  have a := c₁
  rw [_root_.dist_comm] at a
  exact (dist_triangle _ (history P 0 x) _).trans
    ((add_le_add a ((dist_triangle _ (history Q 0 x) _).trans (add_le_add t c₂))).trans_eq
      (by ring))

end
end CoulombR12.VelocityPath
