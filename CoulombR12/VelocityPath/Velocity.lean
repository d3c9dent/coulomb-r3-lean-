import CoulombR12.VelocityPath.Advance

/-! Velocity perturbation on the selected pin. The two histories may have distinct stopping times. -/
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


include d₁ in
lemma measured (bar : A.Tbar ≤ 1) (off : ¬tagged a₀.F a₀.q j) :
    pin (v₁ j) ∈ Icc 0 P.t₁ ∧
    dist (y₁.1 j).2 (P.v (a₀.turn.child j) (pin (v₁ j)) -
      P.v (a₀.turn.father j) (pin (v₁ j))) ≤ 2*boxScaleP0 n v := by
  have no : ¬paired a₀.q j := fun b => off (d₁.real.pair_tag j b)
  have q := Successive.clock_range d₁.real bar a₀.turn ∅ j
  rw [Successive.atEdge,ite_eq_right (fun h => no h.1)] at q
  have g := d₁.error no
  rw [Prod.norm_def] at g
  rw [dist_eq_norm]
  exact ⟨⟨le_max_right ..,max_le q.2 d₁.real.physical_copy.nn⟩,(le_max_right ..).trans g⟩

def factor (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) :=
  4 + peak F w (step F w l) + peak F w (2+2*radius F w)

lemma factor_pos (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) : 0 < factor F w l := by
  have q := radius_pos F w
  unfold factor
  linarith [peak_id F w (step_nn F w l),peak_id F w (by positivity : 0 ≤ 2+2*radius F w),
    step_nn F w l]

lemma difference (u t : H.verts) (s : ℝ) :
    dist (P.v u s-P.v t s) (Q.v u s-Q.v t s) ≤ gap P Q s u + gap P Q s t := by
  rw [dist_eq_norm,sub_sub_sub_comm]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [gap,dist_eq_norm,Prod.norm_def];exact le_max_right ..
  rw [gap,dist_eq_norm,Prod.norm_def];exact le_max_right ..

include d₁ d₂ sm₁ sm₂ same fixed small last r₀ pr p₁ p₂ c₁ c₂ hy in
theorem velocity (off : ¬tagged a₀.F a₀.q j) :
    dist (y₁.1 j).2 (y₂.1 j).2 ≤ factor F w l * r := by
  obtain ⟨ht,m⟩ := measured d₁ r₀.regular.reg.bar off
  obtain ⟨ht',m'⟩ := measured d₂ r₀.regular.reg.bar off
  rw [←same j last.1] at ht' m'
  have t : pin (v₁ j) ∈ Icc 0 σ := ⟨ht.1,ht.2.trans d₁.real.ends⟩
  have q := forward (sm₁ z last.2.2.1) (sm₂ z last.2.2.1) t ht ht'
    (previous r₀ pr d₁ d₂ sm₁ sm₂ same fixed small last p₁ p₂)
  have u := forward (sm₁ _ hy) (sm₂ _ hy) t ht ht'
    (other small p₁ p₂ c₁ c₂)
  have a : gap P Q (pin (v₁ j)) (a₀.turn.child j) + gap P Q (pin (v₁ j)) (a₀.turn.father j) ≤
      peak F w (step F w l)*r + peak F w (2+2*radius F w)*r := by
    rcases Sym2.eq_iff.mp ((a₀.turn.names j).symm.trans last.2.1) with ⟨h,b⟩|⟨h,b⟩
    · rw [h,b];exact add_le_add q u
    rw [h,b,add_comm];exact add_le_add q u
  rw [_root_.dist_comm] at m'
  refine (dist_triangle _ _ _).trans ((add_le_add m
    ((dist_triangle _ _ _).trans (add_le_add ((difference _ _ _).trans a) m'))).trans ?_)
  unfold factor
  linarith only [small]

end
end CoulombR12.VelocityPath
