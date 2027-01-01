import CoulombR12.Measured.Direct
import CoulombR12.Measured.Block
import CoulombR12.Volume.Ordinary

/-! Absorb the density, logarithms and height divisor in a separate mark. -/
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
open Volume (separateFactor constant)
variable {h : ℝ}

lemma separate_le (cal : Calibration B) (A : Graph.Settings) (p : 3 ≤ N) (a : 1 ≤ 2*h) :
    separateFactor cal A N h ≤
      (4*A.A/cal.lower) * Real.log N * N^(Graph.inflation B A.ψ) := by
  have hp : 0 < h := by linarith only [a]
  have np : 0 < N := by linarith
  have gp := log_pos_of_three_le p
  have z := cal.lp
  have y := A.ap
  unfold separateFactor
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (le_mul_of_one_le_right (by positivity) a)
  apply le_of_eq
  field_simp
  norm_num

def factor (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M : ℝ) :=
  (4*A.A/cal.lower) * constant w F.base A * direct F A (size w cal) M

theorem separate_saving (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (mp : 0 ≤ M) (h : Tight F.base A v) :
    ∀ᶠ N : ℝ in atTop, ∀ y : ℝ, 1 ≤ 2*y →
      ENNReal.ofReal (separateFactor cal A N y) *
      (ENNReal.ofReal (constant w F.base A * Real.log N ^ 3) *
        ENNReal.ofReal (direct F A (size w cal) M * gain N)) ≤ saving N := by
  have z := cal.lp
  have a := A.ap
  have c : 0 ≤ constant w F.base A := zero_le_one.trans (le_max_left ..)
  have u := direct_nn F A (size w cal) mp
  have nn : 0 ≤ factor F w cal A M := by unfold factor; positivity
  have x : Graph.inflation F.base A.ψ + -(2*ud) < -ud := by
    linarith only [h.inflation,Initial.ud_pos]
  filter_upwards [PinMoment.log_budget x nn 4,eventually_ge_atTop (3:ℝ)] with N pay p y l
  have np : 0 < N := by linarith
  have gp := log_pos_of_three_le p
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (separate_le cal A p l)) _).trans ?_
  rw [← ENNReal.ofReal_mul (show 0 ≤ constant w F.base A * Real.log N ^ 3 by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_add np] at pay
  refine le_trans (le_of_eq ?_) pay
  unfold gain factor
  ring

end
end CoulombR12.Measured
