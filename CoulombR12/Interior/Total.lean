import CoulombR12.Interior.Joint

/-! Only the unmarked masses are charged after the marked section estimate. -/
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

open Measured (Data Ready anchor times points)
variable {γ : Orientation a₀.q} {S : Finset (Ed a₀.q)} {p : PhasePoint}
    {g₁ g₂ : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (step : Opened a₀ γ root S j)
    (d₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (d₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (fr : Frozen a₀ S v₁ v₂ y₁ y₂)
    (width : 2 ≤ C₀) (h₁ : p ∈ closedBall (history P 0 root) (boxScaleP0 n v))
    (h₂ : p ∈ closedBall (history Q 0 root) (boxScaleP0 n v))
open scoped CoulombR12.Volume
open Volume (laws)
variable (hr : root ∈ a₀.J.verts) {E : Set PhasePoint} {g : Ed a₀.q → RoughPin}
    {Y : ℝ≥0∞} {f : (Ed a₀.q → RoughPin) → ℝ≥0∞}
variable {U : Set (PhasePoint × Seeds.Inner (Seeds.internal a₀))}
    (m : MeasurableSet U)
    (live : ∀ p g z, z ∈ sectionOf (Seeds.internal a₀) U p g →
      Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L root p g z)

include r₀ in
lemma ordinary {J₀ : ℕ} (small : (Seeds.graphOf a₀).edgeSet.ncard ≤ J₀)
    (all : ∀ j, paired a₀.q j → tagged a₀.F a₀.q j) :
    Restriction.mass (laws w cal A v L a₀.F) (Seeds.internal a₀ \ marks a₀) ≤
      ENNReal.ofReal (Volume.ceiling w F.base A) ^ J₀ := by
  let D := Seeds.internal a₀ \ marks a₀
  have d : D.card ≤ J₀ := (Finset.card_le_card Finset.sdiff_subset).trans (Seeds.size small)
  apply le_trans _ (pow_le_pow_right₀ (Stamped.cap_pos w F.base A) d)
  rw [←Finset.prod_const]
  refine Finset.prod_le_prod ?_
  intro j m
  have e := Finset.mem_sdiff.mp m
  have no : ¬tagged a₀.F a₀.q j := fun h => e.2 (Finset.mem_filter.mpr ⟨e.1,h⟩)
  rw [Volume.price_eq _ _ _ _ _ _ _ (mt (all j) no),ite_eq_right no,one_smul]
  exact (r₀.fees.control a₀.q ((Volume.top_pos w).le.trans r₀.lo) r₀.hi j).mass

lemma fee_le (nn : 1 ≤ (n:ℝ)) :
    fee a₀ A v ≤ size (Cuts.diameter A n v 1) := by
  have e : Measured.saving n ≤ 1 := ENNReal.ofReal_le_one.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos nn (by norm_num [Initial.ud]))
  exact mul_le_of_le_one_right' (pow_le_one' e _)

include r₀ pr width hr m live in
theorem total {J₀ : ℕ} (small : (Seeds.graphOf a₀).edgeSet.ncard ≤ J₀)
    (l : Limit a₀ U Y) :
    (volume.prod (innerLaw (laws w cal A v L a₀.F) (Seeds.internal a₀))) U ≤
      size (Cuts.diameter A n v 1) * Y * ENNReal.ofReal (Volume.ceiling w F.base A) ^ J₀ := by
  rcases U.eq_empty_or_nonempty with e|⟨⟨p,t⟩,h⟩
  · rw [e,measure_empty]
    exact bot_le
  have k : t.1 ∈ sectionOf (Seeds.internal a₀) U p (Seeds.extend _ t).1 := by
    change (p,Seeds.read _ (Seeds.extend _ t)) ∈ U
    rwa [Seeds.read_extend]
  obtain ⟨_,_,_,_,d₁,_,_⟩ := live _ _ _ k
  exact (combined r₀ pr width hr m live l).trans
    (mul_le_mul_left (mul_le_mul_left (fee_le r₀.limit.n₁) _) _ |>.trans
      (mul_le_mul_right (ordinary r₀ small d₁.real.pair_tag) _))

end
end CoulombR12.Interior
