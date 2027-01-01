import CoulombR12.FullMark.PairCost

/-! Height, logarithmic factors and cancellation of the graph weight at a separate mark. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FullMark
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
open Measured (Frame Data Ready tolerance multiplier flight anchor)
open MarkPins (enlarged)
open Returns (Weights Threshold Buffered returnCondition)
open FirstEquality (power power_plus power_le)

open Measured (loss Tight)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)} {c₀ : ℝ}

open Volume (constant separateFactor)
def AloneCost (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ v η N : ℝ) :=
  ∀ Q y : ℝ, 0 < Q → 1 ≤ 2*y → inverse F.base A N Q *
    (ENNReal.ofReal (separateFactor cal A N y) *
      (ENNReal.ofReal (constant w F.base A * Real.log N ^ 3) *
        ENNReal.ofReal (N^η * tol w F cal A M C₀ N v Q ^ 2))) ≤
          ENNReal.ofReal (N^exponent A v η)

theorem alone_cost (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ : ℝ) (vp : 0 ≤ v) (he : 0 < η) :
    ∀ᶠ N : ℝ in atTop, AloneCost F w cal A M C₀ v η N := by
  have x : -1+2*loss A v+η < exponent A v η := by
    unfold exponent loss
    linarith [Cuts.ep A]
  have c : 0 ≤ constant w F.base A := zero_le_one.trans (le_max_left ..)
  have a := A.ap
  have z := cal.lp
  have m : 0 ≤ 2*(4*A.A/cal.lower)*constant w F.base A*amplifier w F cal M C₀ ^ 2 := by positivity
  filter_upwards [PinMoment.log_budget x m 4,eventually_ge_atTop (3:ℝ)] with N h l Q y qp b
  have np : 0 < N := by linarith
  have gp := log_pos_of_three_le l
  apply (mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Measured.separate_le cal A l b)) _) _).trans
  rw [inverse,←ENNReal.ofReal_mul (show 0 ≤ constant w F.base A * Real.log N ^ 3 by positivity),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) h
  rw [square cal M C₀ np qp,Real.rpow_add np (-1+2*loss A v)]
  field_simp

end
end CoulombR12.FullMark
