import CoulombR12.PairFlight.Single
import CoulombR12.PairFlight.Visits

/-! A closed return at every reading date is a Borel condition, including equality at the secondary threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OtherEdge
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

    {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁}
    {p p' : PhasePoint} {q : RoughPin} {f f' g g' : Ed a₀.q → RoughPin}
open FirstEquality (Known fixed_label)
open IntervalRemaining (Sparse)
open Admission (witnesses extract origin Sources Eligible domain)
open Monitor (α₀)
variable (len : a = A.Tbar)
open ChordSection (Info zone Path Attain)
open PairFlight (ReturnsTo)
open FirstEquality (Paths minValue minValue_meas)
open ChordData (sharp)
open CoulombR12.Tree (μ₁)
open ChordFlight (spoke_adj spoke_name)
variable {i₀ j₀ : Fin n} {u₀ : a₀.J.verts}

def score (P : GroupSystem n) (i j : Fin n) (s t : ℝ) :=
  max (P.r i j t - sharp n) (FineGate.delay n - |t-s|)

lemma cont (c : ContinuousOn (P.r i₀ j₀) (Icc 0 P.t₁)) (s : ℝ) :
    ContinuousOn (score P i₀ j₀ s) (Icc 0 P.t₁) :=
  by unfold score; fun_prop

lemma rational (h : 0 ≤ P.t₁) (c : ContinuousOn (P.r i₀ j₀) (Icc 0 P.t₁)) :
    ReturnsTo P i₀ j₀ ↔ ∀ q : ℚ, minValue 0 P.t₁ (score P i₀ j₀ q) ≤ 0 := by
  have a (s : ℝ) := (Pins.firstMin_spec h (cont c s)).1
  constructor
  · intro v q
    obtain ⟨t,m,d,r⟩ := v q
    exact (a q).2 t m |>.trans (max_le (sub_nonpos.mpr r) (sub_nonpos.mpr d))
  intro v s
  let δ := minValue 0 P.t₁ (score P i₀ j₀ s)
  have z : δ ≤ 0 := by
    by_contra! g
    obtain ⟨q,x,y⟩ := exists_rat_btwn (show s < s+δ by linarith)
    let t := Pins.firstMin 0 P.t₁ (score P i₀ j₀ q)
    obtain ⟨r,d⟩ := max_le_iff.mp (show score P i₀ j₀ q t ≤ 0 from v q)
    have j : δ ≤ score P i₀ j₀ s t := (a s).2 _ (a q).1
    have l := abs_sub_le t s (q:ℝ)
    rw [abs_of_neg (sub_neg.mpr x)] at l
    exact (lt_irrefl δ) (j.trans_lt (max_lt (r.trans_lt g) (by linarith)))
  exact ⟨_,(a s).1,sub_nonpos.mp (max_le_iff.mp z).2,sub_nonpos.mp (max_le_iff.mp z).1⟩

lemma known {B : ExtendedBackground} {Y : Type} [MeasurableSpace Y]
    {P₀ : Y → GroupSystem n} (h : Paths B P₀) (i j : Fin n) :
    Known fun x => ReturnsTo (P₀ x) i j := by
  have M (q : ℚ) : Measurable fun x => minValue 0 (P₀ x).t₁ (score (P₀ x) i j q) :=
    minValue_meas measurable_const h.stop h.nn (fun x => cont (h.length i j x) q)
      (fun _ m v => ((h.dist i j m v).sub measurable_const).max
        (measurable_const.sub (m.sub measurable_const).abs))
  exact (Known.all (fun q => Known.le (M q) measurable_const)).congr fun x =>
    (rational (h.nn x) (h.length i j x)).symm

end
end CoulombR12.OtherEdge
