import CoulombR12.Triangle.Cover
import CoulombR12.ChordFlight.Prefix

/-! Integrate over the whole time-velocity pair by a supremum of prefixes. There is no regularity assumption on the history selection. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Triangle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit Pass gate clamp delay sweep narrow wide)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ : Measure R3} {U : Set RoughPin}
    (pn : Sizes F w Z α k b l n)

def pay (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base) (D R N : ℝ) :=
  ENNReal.ofReal (Route.toll a T R * ChordData.slow N) +
  ENNReal.ofReal (Route.size R) * ENNReal.ofReal (width w cal * narrow N) +
  charge F w cal D N

variable [IsProbabilityMeasure μ]
    {E : Set RoughPin}
    (f : E → GroupSystem n)
    (u : ∀ e : E, Trace chk w cal α m i j o (f e) e.val)
    (same : ∀ e v : E, common (f e) (f v) j o)

include pn u same in
theorem measure (rp : 0 < R) :
    FreePin.ref a T R μ E ≤ pay F w cal D R n := by
  apply ChordFlight.past _ _ (fun e => (f e).t₁)
  intro i₀
  obtain ⟨V,c,z,t,r⟩ := (u i₀).gate
  obtain ⟨Y,p,l₀⟩ := (u i₀).track
  obtain ⟨b₀,b₁,E₀,a₀,q₀,y⟩ := (u i₀).base
  have b : ∀ t ∈ Icc 0 (f i₀).t₁, dist (history (f i₀) t o) (Y t) ≤ sharp n :=
    fun _ h => (l₀ _ h).trans pn.parent
  let G := bad w chk m (clamp (f i₀) j) Y V
  have sub : {x | ∃ e : E, e.val = x ∧ (f e).t₁ ≤ (f i₀).t₁} ⊆
      cut n ∪ Prod.fst ⁻¹' E₀ ∪ (Fork.launch ⁻¹' G ∩ Route.phys T) := by
    rintro _ ⟨e,rfl,h⟩
    exact cover pn (u e) h (same e i₀) r t b b₁ y
  have one := zero_lt_one.trans_le pn.nn
  have early := Route.early_cost ((Primitive.center F).1.trans F.origin.2) rp
    (ChordData.slow_pos one) (Real.rpow_le_one_of_one_le_of_nonpos pn.nn (by norm_num)) μ
  have clk : Jump.Clock (FreePin.ref a T R μ) (ENNReal.ofReal (Route.size R)) := by
    simpa only [one_mul] using Jump.clock_of rp (show FreePin.ref a T R μ ≤
      (1:ℝ≥0∞) • FreePin.ref a T R μ from by rw [one_smul])
  have shot := (RepeatMeasure.project rp a T μ G).trans
    (bill pn.nn rp (FineGate.clamp_cont (u i₀).ph j) p c z)
  exact (measure_mono sub).trans ((measure_union_le ..).trans
    (add_le_add ((measure_union_le ..).trans
      (add_le_add early ((clk.cost a₀).trans (mul_le_mul_right q₀ _)))) shot))

end
end CoulombR12.Triangle
