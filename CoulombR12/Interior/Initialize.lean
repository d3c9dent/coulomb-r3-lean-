import CoulombR12.Interior.Diameter

/-! Move the single absolute reading to the tested phase at time zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Interior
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

variable (r₁ : Realizes F w cal A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o
    v₁ 0 a₀.F a₀.S P)
    (r₂ : Realizes F w cal A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o
      v₂ 0 a₀.F a₀.S Q)
    (pr : Proper a₀.q.order)
variable (mv : Moved a₀ v₁ v₂)
variable (a₁ : Related a₀.turn a₀.origin ∅ v₁
      (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) (boxScaleP0 n v) P y₁)
    (a₂ : Related a₀.turn a₀.origin ∅ v₂
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) (boxScaleP0 n v) Q y₂)
open Successive (atEdge datum_eq clock_range uncast reorient reading)
variable (r₀ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    {γ : Orientation a₀.q} {S : Finset (Ed a₀.q)}
open Reduction.Blocks (embedEdge)
variable (sub : V ⊆ a₀.J.verts) (seen : Agreed a₀ V v₁ v₂ y₁ y₂)
    (bd : Closed F A a₀ hn hc V) (bd' : Closed F A a₀ hn hc' V)
    (start : Successive.Starts P Q root n v (2*C₀))

lemma at_zero (hp : 0 ≤ P.t₁) (hq : 0 ≤ Q.t₁) (nn : 1 ≤ (n:ℝ)) (width : 2 ≤ C₀)
    {z : PhasePoint} (i : z ∈ closedBall (history P 0 root) (boxScaleP0 n v))
    (j : z ∈ closedBall (history Q 0 root) (boxScaleP0 n v)) :
    Successive.Starts P Q root n v (2*C₀) := by
  have b : ‖history P 0 root - history Q 0 root‖ ≤ C₀ * boxScaleP0 n v := by
    rw [←dist_eq_norm]
    refine (dist_triangle_left _ _ z).trans ?_
    have h := add_le_add (mem_closedBall.mp i) (mem_closedBall.mp j)
    rw [←two_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right width
      (boxScaleP0_pos (zero_lt_one.trans_le nn)).le)
  refine ⟨0,⟨le_rfl,le_min hp hq⟩,?_⟩
  rw [err,mul_assoc,two_mul]
  rw [Prod.norm_def] at b
  exact add_le_add ((le_max_left ..).trans b) ((le_max_right ..).trans b)

lemma route_full (hr : root ∈ a₀.J.verts) :
    Restore.Route H a₀.J.verts root (sectionTree a₀.q.tree a₀.J.verts) := by
  refine ⟨hr,fun _ _ e => a₀.span e.1,fun _ _ e => e.2.1,?_⟩
  intro y i
  apply (a₀.held.connect root hr y i).mono
  intro x y m
  have e : a₀.J.Adj x y := m.2
  exact ⟨m.1,a₀.J.edge_vert e,a₀.J.edge_vert e.symm⟩

include r₀ r₁ r₂ pr a₁ a₂ start in
theorem old_root (hr : root ∈ a₀.J.verts)
    (eq : ∀ j ∈ Seeds.internal a₀, (v₁ j,y₁.1 j) = (v₂ j,y₂.1 j)) :
    dist y₁.2 y₂.2 ≤ Cuts.diameter A n v 1 := by
  have u : Moved a₀ v₁ v₂ := fun j h p => (p (congrArg Prod.fst (eq j h))).elim
  have seen : Agreed a₀ a₀.J.verts v₁ v₂ y₁ y₂ := by
    intro x i y m e
    exact Prod.mk.inj (eq _ ((Chords.inside_mem _).mpr (a₀.held.internal i m e)))
  obtain ⟨hn,hc,_⟩ := r₁.pay.2
  obtain ⟨_,hc',_⟩ := r₂.pay.2
  have a := keep r₁ r₂ pr u a₁ a₂ r₀ Subset.rfl seen
    (closed_full r₁ r₀.tiny hn hc) (closed_full r₂ r₀.tiny hn hc') start (.inl rfl) (route_full hr)
  have z := home (x:=a₀.origin) r₁ r₂ pr u a₀.stay a₀.isRoot
  have d := r₂.fits a₀.origin
  rw [←z] at d
  have cost := a _ a₀.stay _ ⟨le_max_right ..,le_min (r₁.fits _) d⟩
  rw [dist_eq_norm,a₁.root,a₂.root,←z,Prod.norm_def]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans cost

end
end CoulombR12.Interior
