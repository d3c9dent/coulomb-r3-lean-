import CoulombR12.Interior.Entry

/-! The marked parent comparison after moving the absolute initialization. -/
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
variable (step : Opened a₀ γ root S j) (fr : Frozen a₀ S v₁ v₂ y₁ y₂)
    {u : ℝ} (sc : Successive.Budget w A n v u)
open Successive (cost pinFee swing freeze factor factor_pos paid_one paid_both flight)
open Restoration (Stays edge_cross)
open Restore (keeps)

include r₁ r₂ pr a₁ a₂ r₀ start step fr in
theorem compare (sh : Volume.OnShell L a₀.F hn hc) (sh' : Volume.OnShell L a₀.F hn hc') :
    Successive.Comparison w F.base A P Q (γ.father j) 8 (2*C₀) v (L.speed j) := by
  obtain ⟨_,_,_,h,_⟩ := r₁.pay
  obtain ⟨_,_,_,h',_⟩ := r₂.pay
  have v₀ := r₀.regular
  have cap := r₀.limit
  have m := (current step).2
  have eq : j.val = s(γ.father j,γ.child j) := (γ.names j).trans Sym2.eq_swap
  have tag := (r₁.tags hn hc j).mp m
  have tag' := (r₂.tags hn hc' j).mp m
  have speed := (sh j m).1.1
  have speed' := (sh' j m).1.1
  have sc : Successive.Budget w A n v (L.speed j) :=
    ⟨r₀.lo,cap.n₁,L.pos j,speed.trans (min_le_left ..)⟩
  rw [eq] at tag tag' speed speed'
  obtain ⟨s,hs,a⟩ := entry r₁ r₂ pr a₁ a₂ r₀ start step fr sc
  have ne : (γ.father j).val ≠ (γ.child j).val :=
    fun x => (Successive.down step.away j).1.ne (Subtype.ext x)
  have b := paid_both v₀ h h' tag tag' cap sc ne speed speed'
  have t₁ : duration P Q ≤ F.base.T := (min_le_left ..).trans h.data.stop
  have e : 0 ≤ factor w * cost A n v (L.speed j) := mul_nonneg (factor_pos w).le sc.positive.le
  have stay : Stays P Q (γ.father j) (swing w F.base 8 (2*C₀) * cost A n v (L.speed j)) := by
    intro t ht
    have p := Restore.rate_nn F.base
    apply (Restore.transfer (h.twin h') t₁ e b hs ht).trans
    rw [swing,mul_assoc,add_mul]
    apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right p
      (Restoration.apart (t₁.trans F.base.hT_le_one) hs ht))) (add_le_add a le_rfl)
      (add_nonneg (Restoration.phase_nn ..) e) (Real.exp_pos _).le
  have start : ‖history P 0 (γ.father j) - history Q 0 (γ.father j)‖ ≤ swing w F.base 8 (2*C₀) * cost A n v (L.speed j) := by
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (stay 0 ⟨le_rfl,(h.twin h').ha⟩)
  refine ⟨stay,start,?_⟩
  intro t ht
  have u := flight (Restore.actual h) (paid_one v₀ h tag cap sc ne speed) (history Q 0 (γ.father j)) ht
  rw [freeze,mul_right_comm,add_mul]
  exact u.trans (mul_le_mul_of_nonneg_right (add_le_add start le_rfl) (Real.exp_pos _).le)

end
end CoulombR12.Interior
