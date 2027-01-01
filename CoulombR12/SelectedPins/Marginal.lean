import CoulombR12.DoubleLaunch.Rate
import CoulombR12.RepeatVolume.Total
import CoulombR12.AnchorMeasure.Project

/-! Marginalization on one or two readings. All remaining ordinary laws enter only through their total mass. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SelectedPins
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
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}
    {B : (Ed a₀.q → RoughPin) → Prop} {g g' : Ed a₀.q → RoughPin}
    (r₀ : Ready F w cal A Λ d M ε D Z v C k b n J₁)
    (len : a = A.Tbar) (off : Plain a₀ h.slot.val) (sz : (internal a₀).card ≤ J₀)
    (pn : FineGate.Sizes F w Z χ k b J₀ n)

section
variable {I : Type} [DecidableEq I] {u v : I} {ν : I → Measure RoughPin}
    [∀ i, SigmaFinite (ν i)] {E : Set (I → RoughPin)}
def two (g : I → RoughPin) (u v : I) (p : RoughPin × RoughPin) :=
  update (update g u p.1) v p.2

lemma pair (m : MeasurableSet E) (e : u ≠ v) (g : I → RoughPin) :
    lmarginal ν {u,v} (E.indicator (fun _ => 1)) g = ((ν u).prod (ν v)) (two g u v ⁻¹' E) := by
  have a : Measurable (two g u v) := by
    unfold two
    have h : Measurable (fun q : RoughPin × RoughPin => update g u q.1) :=
      measurable_update'.comp (measurable_const.prodMk measurable_fst)
    exact measurable_update'.comp (h.prodMk measurable_snd)
  rw [lmarginal_insert _ (measurable_const.indicator m) (by simpa using e : u ∉ ({v} : Finset I)),
    lmarginal_singleton,←lintegral_indicator_one (m.preimage a),
    lintegral_prod _ (measurable_one.indicator (m.preimage a)).aemeasurable]
  rfl

omit [∀ i, SigmaFinite (ν i)] in
lemma one (m : MeasurableSet E) (g : I → RoughPin) :
    lmarginal ν {u} (E.indicator (fun _ => 1)) g = ν u (update g u ⁻¹' E) := by
  have a : Measurable (update g u : RoughPin → I → RoughPin) :=
    measurable_update'.comp (measurable_const.prodMk measurable_id)
  rw [lmarginal_singleton,←lintegral_indicator_one (m.preimage a)]
  rfl
end

def cost (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (J₀ n : ℕ) :=
  power n (-Initial.ud)*ENNReal.ofReal (Volume.ceiling w F.base A) ^ J₀

include r₀ sz off in
theorem lift (L : Volume.Shell a₀.q)
    (J : Finset (Ed a₀.q)) (m : J ⊆ internal a₀ \ {h.slot.val})
    (b₀ : ∀ E : Set (Ed a₀.q → RoughPin), MeasurableSet E → (∀ g ∈ E, B g) →
      ∀ g, lmarginal (laws w cal A v L a₀.F) J (E.indicator (fun _ => 1)) g ≤
        power n (-Initial.ud)) :
    allows (laws w cal A v L a₀.F) (internal a₀ \ {h.slot.val}) 0 (cost F w A J₀ n) B := by
  intro E me b₁
  refine (Restriction.const_margin m (measurable_const.indicator me) (p:=0)
    (fun g _ => b₀ E me b₁ g)).trans (mul_le_mul_right ?_ _)
  have s : ((internal a₀ \ {h.slot.val}) \ J).card ≤ J₀ :=
    (Finset.card_le_card Finset.sdiff_subset).trans
      ((Finset.card_le_card Finset.sdiff_subset).trans sz)
  refine le_trans ?_ (pow_le_pow_right₀ (Stamped.cap_pos w F.base A) s)
  rw [←Finset.prod_const]
  refine Finset.prod_le_prod fun i hi => ?_
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1
  obtain ⟨t,p⟩ := off i a (by simpa using b)
  rw [Volume.price_eq _ _ _ _ _ _ _ p,ite_eq_right t,one_smul]
  exact (r₀.fees.control a₀.q ((Volume.top_pos w).le.trans r₀.lo) r₀.hi i).mass

end
end CoulombR12.SelectedPins
