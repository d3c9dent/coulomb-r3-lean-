import CoulombR12.AnchorMeasure.Amount

/-! The second absolute initialization costs at most the twenty-fourth power of the incident weight threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AnchorMeasure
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
    (r₀ : Ready F w cal A Λ d M ε D Z v 2 k b n J₁)
    (a₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (a₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (lim : Limit F w cal A Λ d M ε D Z v χ n)
    (pr : Successive.Proper a₀.q.order)
    (mem : j ∈ internal a₀) (pair : paired a₀.q j)
    (l : z₁ ∈ closedBall (history P 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r : z₂ ∈ closedBall (history P 0 (a₀.turn.child j)) (boxScaleP0 n v))
    (l' : z₁ ∈ closedBall (history Q 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r' : z₂ ∈ closedBall (history Q 0 (a₀.turn.child j)) (boxScaleP0 n v))

open Returns.Chart (Twin)
open FullMark (inverse exponent)
open Interior (size size_center innerLaw)
variable {p : PhasePoint × PhasePoint} {g g₁ : Ed a₀.q → RoughPin}
    {u : PhasePoint} {E : Set (PhasePoint × PhasePoint)}
    (price : FullMark.Prices F w cal A M 2 v η n J₁)

def loss (χ : ℝ) := 6 * (4*χ)

def ReadyBox (F : FlowData a σ) (w : Coordinates.Range) (Z : ℝ) (k b n : ℕ) (χ : ℝ) :=
   2*Restore.finalCost w F.base Z k (buffer w b) 0 4 ≤ (n:ℝ)^χ

theorem boxes (F : FlowData a σ) (w : Coordinates.Range) (Z : ℝ) (k b : ℕ) (cp : 0 < χ) :
    ∀ᶠ n : ℕ in atTop, ReadyBox F w Z k b n χ :=
  ((tendsto_rpow_atTop cp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _

theorem second_bound (nn : 1 ≤ (n:ℝ)) (vp : 0 ≤ v) (h : ReadyBox F w Z k b n χ) :
    second F w Z k b n χ ≤ size (boxScaleP0 n v) * power n (loss χ) := by
  have np := zero_lt_one.trans_le nn
  let r := boxScaleP0 n v
  have q : 2 * SingleAnchor.span F w Z k b n χ ≤ r * (n:ℝ)^(4*χ) := by
    rw [SingleAnchor.span,←mul_assoc]
    apply (mul_le_mul_of_nonneg_right h (boxScaleP0_pos np).le).trans
    unfold r boxScaleP0
    rw [←Real.rpow_add np,←Real.rpow_add np,←Real.rpow_add np,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le nn (by linarith only [vp])
  have c : size (r * (n:ℝ)^(4*χ)) = size r * power n (loss χ) := by
    rw [Interior.size_pow (boxScaleP0_pos np).le (by positivity),FirstEquality.power,loss,
      mul_comm 6,Real.rpow_mul np.le (4*χ) 6,Real.rpow_ofNat]
  exact le_trans (measure_mono (closedBall_subset_closedBall q)) c.le

end
end CoulombR12.AnchorMeasure
