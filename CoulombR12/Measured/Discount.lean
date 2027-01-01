import CoulombR12.Measured.Fast

/-! Reduce both block volumes to a common speed-weighted initial phase bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

open Initial (ud)
open MarkPins (widen)
def amp (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base) (M C₀ : ℝ) :=
  (1+2*growth F.toDensity)*multiplier w F cal M C₀

def fullFee (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base) (M C₀ : ℝ) :=
  amp w F cal M C₀ ^ 2 * Initial.price F (size w cal/4)

lemma size_four (w : Coordinates.Range) (cal : Calibration B) : 1 ≤ size w cal/4 := by
  unfold size
  linarith [one_le_mul_of_one_le_of_one_le (TreeVolume.boundsR B w.β).1 cal.cq]

lemma ordinary_price (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (M C₀ v : ℝ) (A : Graph.Settings) (np : 0 < N) (qp : 0 < q₁)
    (small : q₁ ≤ N^(-ud)) :
    MarkPins.first F (tolerance w F cal A M C₀ N v q₁) (size w cal*q₁) ≤
      fullFee w F cal M C₀ * N^(Initial.saved (loss A v)) * q₁ := by
  have a := Initial.small_price (R:=size w cal/4) (ψ:=loss A v) F np qp.le small
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left a (sq_nonneg (amp w F cal M C₀))).trans_eq
    (by unfold fullFee; ring))
  unfold MarkPins.first tolerance widen amp Successive.cost Initial.firstFee loss
  rw [mul_pow _ (multiplier _ _ _ _ _ * _),mul_pow (multiplier _ _ _ _ _),
    Initial.wide_sq np qp]
  apply le_of_eq
  field_simp

lemma improved_price (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (M C₀ v : ℝ) (A : Graph.Settings) (n₁ : 1 ≤ (n:ℝ)) (big : (n:ℝ)^(-ud) ≤ q₁) :
    MarkPins.fast F n (tolerance w F cal A M C₀ n v q₁) (size w cal*q₁) ≤
      fullFee w F cal M C₀ * (n:ℝ)^(Initial.saved (loss A v)) * q₁ := by
  have np := zero_lt_one.trans_le n₁
  have qp := (Real.rpow_pos_of_pos np _).trans_le big
  have a := Initial.fast_price (ψ:=loss A v) F n₁ (size_four w cal) big
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left a (sq_nonneg (amp w F cal M C₀))).trans_eq
    (by unfold fullFee; ring))
  have h : 0 < min (Initial.lag F/4) 1 := by positivity [Initial.lag_pos F]
  unfold MarkPins.fast tolerance widen amp Successive.cost Initial.secondFee LaunchTest.speed loss
  rw [mul_pow _ (multiplier _ _ _ _ _ * _),mul_pow (multiplier _ _ _ _ _),
    Initial.wide_sq np qp]
  apply le_of_eq
  field_simp

end
end CoulombR12.Measured
