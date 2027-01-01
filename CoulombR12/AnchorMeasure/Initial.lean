import CoulombR12.SingleAnchor.Single

/-! The two new initialization balls satisfy the joint marked test with date zero for all histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AnchorMeasure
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
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v 2 k b n J₁)
    (a₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (a₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (lim : Limit F w cal A Λ d M ε D Z v χ n)
    (pr : Successive.Proper a₀.q.order)
    (mem : j ∈ internal a₀) (pair : paired a₀.q j)
    (l : z₁ ∈ closedBall (history P 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r : z₂ ∈ closedBall (history P 0 (a₀.turn.child j)) (boxScaleP0 n v))
    (l' : z₁ ∈ closedBall (history Q 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r' : z₂ ∈ closedBall (history Q 0 (a₀.turn.child j)) (boxScaleP0 n v))

include r₀ a₁ pair l r in
theorem initial :
    DatedPin.Block F J₁ (FullMark.tol w F cal A M 2 n v (L.speed j)) (L.speed j)
      (Measured.size w cal) 0 z₁ (z₂-z₁) := by
  have tag := a₁.real.pair_tag _ pair
  have sc := Data.scale r₀.toFrame a₁ tag
  have m : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,a₁.real.physical_copy.nn⟩
  have p : ‖z₂-z₁ - point (H:=H) P (a₀.turn.child j) (a₀.turn.father j) 0‖ ≤
      2*boxScaleP0 n v := by
    rw [←dist_eq_norm,two_mul]
    exact (dist_sub_sub_le ..).trans (add_le_add (mem_closedBall.mp r) (mem_closedBall.mp l))
  have h := FullMark.witness r₀.toFrame a₁ tag l m (p.trans
    ((le_add_of_nonneg_left (by unfold Passages.radius; positivity [cal.Cp,zero_le_one.trans r₀.M₁,sc.pos] :
      0 ≤ cal.C*(1+M) * Passages.radius n (L.speed j))).trans
       (Measured.central sc cal M 2 (zero_le_one.trans r₀.M₁))))
  refine ⟨⟨_,a₁.initial (a₀.turn.father j),(mem_closedBall.mp l).trans
    (sc.start.trans (FullMark.lo sc cal M 2))⟩,?_,?_⟩
  · have u := a₁.real.marked_bound r₀.bounds a₀.turn a₁.shell j tag m
    have s := (Volume.radius_small r₀.limit.n₁ ((Volume.top_pos w).le.trans r₀.lo) r₀.hi).2
    have t : ‖point (H:=H) P (a₀.turn.child j) (a₀.turn.father j) 0‖ ≤
        Volume.radius w cal (L.speed j) := by
      rw [Prod.norm_def]
      exact max_le u.1 u.2
    rw [Measured.size_eq]
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add p t).trans
      (by linarith only [s,(Data.bounds a₁ tag).1]))
  intro big
  exact (h.alternative (zero_lt_one.trans_le sc.large) sc.pos
    ((Measured.room sc cal M 2).trans (FullMark.smaller sc cal M 2))).resolve_left
      (fun f => big.not_ge (FullMark.slow sc cal M 2 f))

end
end CoulombR12.AnchorMeasure
