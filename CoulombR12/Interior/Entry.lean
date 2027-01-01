import CoulombR12.Interior.Marks

/-! The last translation before a marked cut enters at its own recorded time. -/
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

include r₁ r₂ pr a₁ a₂ r₀ start step fr sc in
lemma entry : ∃ t ∈ common P Q, err P Q (γ.father j) t ≤ pinFee 8 (2*C₀) * cost A n v u := by
  have cp := r₀.width
  by_cases e : γ.father j = root
  · obtain ⟨s,hs,b⟩ := start
    rw [e]
    exact ⟨s,hs,b.trans (mul_le_mul (by unfold pinFee; linarith) sc.start
      (boxScaleP0_pos (zero_lt_one.trans_le sc.large)).le (by unfold pinFee; positivity))⟩
  have p := priority step e
  let V := Successive.left a₀.q.tree root (links a₀ S) ∅ ∩ a₀.J.verts
  have see : Agreed a₀ V v₁ v₂ y₁ y₂ :=
    fun x i y k a => pinned step fr x y i.2 k.2 a (p.untouched i.1 k.1 a)
  obtain ⟨hn,hc,_⟩ := r₁.pay.2
  obtain ⟨_,hc',_⟩ := r₂.pay.2
  have tags : ∀ f ∈ links a₀ S, embedEdge H f ∈ a₀.F ∧ f ∈ a₀.q.tree.edgeSet := by
    rintro _ ⟨i,_,rfl,t⟩
    exact ⟨t,i.property⟩
  have mv := moved step fr
  have a : keeps P Q V (Cuts.diameter A n v 1) :=
    keep r₁ r₂ pr mv a₁ a₂ r₀ inter_subset_right see
      (closed_part r₁ r₀.regular.reg r₀.tiny hn hc p tags)
      (closed_part r₂ r₀.regular.reg r₀.tiny hn hc' p tags)
      start (.inr ⟨j,current step⟩) (region_route step.inside _)
  obtain ⟨z,hz,g,h⟩ := p.entrance
  have k := (ends γ (current step).1).2
  have iz := earlier step.inside g k
  obtain ⟨ht,d,_⟩ := translate r₁ r₂ pr mv a₁ a₂ r₀ iz k g.1
    (pinned step fr _ _ iz k g.1 h)
  refine ⟨_,ht,(edge_cross P Q z (γ.father j) _).trans ?_⟩
  have x₁ := (a z ⟨hz,iz⟩ _ ht).trans sc.diameter
  have y := d.trans (mul_le_mul_of_nonneg_left sc.start (by norm_num))
  apply (add_le_add x₁ y).trans
  unfold pinFee
  linarith only [mul_nonneg cp sc.positive.le]

end
end CoulombR12.Interior
