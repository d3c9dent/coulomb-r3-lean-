import CoulombR12.SingleAnchor.Shift

/-! A retained ordinary pin determines its signed relative phase independently of every other date. -/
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

open TreeVolume (Fits truth cell_near)
open Successive (atEdge datum_eq clock_range uncast reorient reading)
open Restoration (activeTime)

lemma same_clock (off : ¬Volume.paired a₀.q j) (ht : v₁ j = v₂ j) :
    atEdge a₀.turn ∅ v₁ (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) j =
      atEdge a₀.turn ∅ v₂ (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) j := by
  unfold atEdge
  rw [ite_eq_right (fun e => off e.1),ite_eq_right (fun e => off e.1),ht]

include r₁ a₁ a₂ in
lemma distance (j : Ed a₀.q) (off : ¬Volume.paired a₀.q j) (ht : v₁ j = v₂ j) (eq : y₁.1 j = y₂.1 j) :
    let s := atEdge a₀.turn ∅ v₁ (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) j
    let u := ‖Restoration.segment P (a₀.turn.child j) (a₀.turn.father j) s - Restoration.segment Q (a₀.turn.child j) (a₀.turn.father j) s‖
    u ≤ 2*boxScaleP0 n v ∧ (j.val ∈ a₀.q.order.forest.edgeSet → u = 0) := by
  intro s u
  have p := boxScaleP0_pos (d:=v) (show 0 < (n:ℝ) by
    obtain ⟨_,hn,_⟩ := r₁.pay
    exact_mod_cast (show 0 < n by omega))
  by_cases f : j.val ∈ a₀.q.order.forest.edgeSet
  · have d := ((a₁.kept j f).symm.trans eq).trans (a₂.kept j f)
    rw [datum_eq,datum_eq,←same_clock off ht] at d
    have z : u = 0 := norm_sub_eq_zero_iff.mpr d
    exact ⟨z.trans_le (by positivity),fun _ => z⟩
  have k : ¬Volume.paired a₀.q j := fun a => f (r₁.kept j a)
  have b := cell_near p (((a₁.free j f).symm.trans (congrArg (TreeVolume.cell _) eq)).trans (a₂.free j f))
  rw [truth,truth,←ht] at b
  refine ⟨?_,fun e => (f e).elim⟩
  unfold u s atEdge
  rw [ite_eq_right (fun e => k e.1)]
  exact b

include r₁ r₂ a₁ a₂ in
lemma fixed (bar : A.Tbar ≤ 1) (fit : Fits a₀.turn ∅ v₁ (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S))
    (j : Ed a₀.q) (off : ¬Volume.paired a₀.q j) (name : j.val = s(x,y)) (ht : v₁ j = v₂ j) (eq : y₁.1 j = y₂.1 j) :
    let c := scene a₀.q a₀.i v₁ 0 a₀.F a₀.S
    let s := activeTime c x y
    s ∈ common P Q ∧ distE P Q x y s ≤ 8*boxScaleP0 n v ∧
    (c.forest.Adj x y → dy P Q x y s = 0 ∧ dw P Q x y s = 0) := by
  intro c s
  have u := clock_range r₁ bar a₀.turn ∅ j
  have u' := clock_range r₂ bar a₀.turn ∅ j
  rw [←same_clock off ht] at u'
  unfold s
  rw [←Successive.reading r₁ fit j name]
  have a := uncast (P:=P) (Q:=Q) (i:=x.val) (j:=y.val) u.1
  rw [reorient (x:=x) (y:=y) a₀.turn j name] at a
  obtain ⟨r,b⟩ := distance r₁ a₁ a₂ j off ht eq
  have pos : 0 ≤ Coordinates.duration P Q := le_min r₁.physical_copy.nn r₂.physical_copy.nn
  refine ⟨⟨le_max_right ..,max_le (le_min u.2 u'.2) pos⟩,?_,?_⟩
  · exact a.trans ((mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring))
  intro e
  have f : j.val ∈ a₀.q.order.forest.edgeSet := by rw [name]; exact e
  rw [b f,mul_zero,distE] at a
  exact ⟨norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans a),
    norm_le_zero_iff.mp ((le_add_of_nonneg_left (norm_nonneg _)).trans a)⟩

end
end CoulombR12.SingleAnchor
