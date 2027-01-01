import CoulombR12.PairTree.Tickets

/-! Tonelli estimate for a root and one edge, with all remaining tree pins integrated. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairTree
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
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)

open PairStage (Entry Captured Lone)
open OtherEdge (AtMark)
open VelocityTest (keptSet)
open Flight (adjusted_pos)
open FirstEquality (mem_label)
variable (z : Entry obs ε η k a₀) (rk : graphNullity (graphOf a₀).coe = 0)
    (main : label a₀.q j = name z.e)
    (atM : AtMark z j) {i₀ : Sym2 (Fin n)}

open Restriction (localCost)
open TreeVolume (Config pack)
variable {B₀ K : ℝ≥0∞} {J₀ : ℕ} {E : Set (PhasePoint × RoughPin)}
    (abo : Volume.OrdinaryFees w F.base A n) (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (sz : (internal a₀).card ≤ J₀)
    (mj : j ∈ internal a₀) (pl : Plain a₀ j)

def bill (j : Ed a₀.q) (E : Set (PhasePoint × RoughPin)) (c : ℝ≥0∞)
    (p : Config (Ed a₀.q)) := E.indicator (fun _ => c) (p.2,p.1 j)

lemma bill_meas (j : Ed a₀.q) (mE : MeasurableSet E) (c : ℝ≥0∞) :
    Measurable (bill (a₀:=a₀) j E c) :=
  (measurable_const.indicator mE).comp
    (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))

include abo vp vl pl sz in
lemma residual (cal : Calibration F.base) (L : Volume.Shell a₀.q) :
    (∏ i ∈ internal a₀ \ {j}, laws w cal A v L a₀.F i univ) ≤
      ENNReal.ofReal (Volume.ceiling w F.base A)^J₀ := by
  have w₁ : (internal a₀ \ {j}).card ≤ J₀ :=
    (Finset.card_le_card Finset.sdiff_subset).trans sz
  refine le_trans ?_ (pow_le_pow_right₀ (Stamped.cap_pos w F.base A) w₁)
  rw [←Finset.prod_const]
  refine Finset.prod_le_prod fun i h => ?_
  obtain ⟨u,l⟩ := Finset.mem_sdiff.mp h
  have q := pl i u (fun e => l (Finset.mem_singleton.mpr e))
  rw [Volume.price_eq _ _ _ _ _ _ _ q.2,ite_eq_right q.1,one_smul]
  exact (abo.control _ vp vl i).mass

include abo vp vl pl sz mj in
theorem integrate (cal : Calibration F.base) (L : Volume.Shell a₀.q) (mE : MeasurableSet E)
    (c : ℝ≥0∞) :
    localCost (laws w cal A v L a₀.F) (internal a₀) (bill (a₀:=a₀) j E c) ≤
      ENNReal.ofReal (Volume.ceiling w F.base A)^J₀ *
        (c * (volume.prod (laws w cal A v L a₀.F j)) E) := by
  rw [localCost,mul_comm _ (c * _),Measure.prod_apply mE,
    ←lintegral_const_mul _ (measurable_measure_prodMk_left mE),
    ←lintegral_mul_const' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro x
  have mf := (bill_meas (a₀:=a₀) j mE c).comp
    (measurable_id.prodMk (measurable_const (a:=x)))
  refine le_trans ?_ (mul_le_mul_right (residual abo vp vl sz pl cal L) _)
  apply Restriction.const_margin (Finset.singleton_subset_iff.mpr mj) mf
  intro g _
  rw [lmarginal_singleton,←lintegral_indicator_const
    (mE.preimage (show Measurable (Prod.mk x : RoughPin → PhasePoint × RoughPin) from
      measurable_const.prodMk measurable_id))]
  apply le_of_eq
  apply lintegral_congr
  intro y
  by_cases m : (x,y) ∈ E <;> simp [bill, m]

end
end CoulombR12.PairTree
