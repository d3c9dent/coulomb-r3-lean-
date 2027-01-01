import CoulombR12.CutDetails.Boundary
import CoulombR12.Initial.Radii

/-! Raw exponents for the cut primitive, diameter, parent and last integrated mark. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CutDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Restore
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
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
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

open Restoration (width width_nn Bridges count_trail linkAt no_repeat deleted_bill Close segment backwards
  edge_eq dv err_c phase_nn apart)
variable {X M₀ u₀ : ℝ} {J₀ : SimpleGraph H.verts}

open PinMoment (hν)
variable {E G H₀ R₁ : ℝ}

open Restoration (fraction)
variable {P₀ C₀ : ℝ}

open FixedCoordinates (Prepared)
open Cuts (exponent)
variable {q₁ : ℝ} {i₀ j₀ : Fin n}

theorem discount (np : 0 < N) (q : ℝ) :
    toll w B A N q =
      4*bulkTraceConst B w.β * Real.sqrt (A.A*Real.log N) *
        ((N^(-(1/2:ℝ)) / Real.sqrt q)*N^(exponent A/2)) := by
  unfold toll unit Marks.wide Passages.radius
  rw [Real.rpow_neg np.le,← Real.sqrt_eq_rpow]
  ring

theorem telescope (np : 0 < N) :
    toll w B A N 1 =
      4*bulkTraceConst B w.β * Real.sqrt (A.A*Real.log N) *
        (N^(-(1/2:ℝ))*N^(exponent A/2)) := by
  rw [discount np,Real.sqrt_one,div_one]

theorem heights (np : 0 < N) (v q : ℝ) :
    Successive.cost A N v q = (N^(-(1/2:ℝ)) / Real.sqrt q)*N^(3*exponent A+5*v) ∧
    Cuts.diameter A N v q = (N^(-(1/2:ℝ)) / Real.sqrt q)*N^(2*exponent A+4*v) := by
  rw [Real.rpow_neg np.le,← Real.sqrt_eq_rpow]
  exact ⟨rfl,rfl⟩

theorem cancel (np : 0 < N) (qp : 0 < q₁) :
    N * Successive.cost A N v q₁ ^ 4 * q₁^2 = N^(-1+12*exponent A+20*v) ∧
    q₁*Successive.cost A N v q₁ ^ 2 = N^(-1+6*exponent A+10*v) := by
  let d := 3*exponent A + 5*v
  have sq : Successive.cost A N v q₁ ^ 2 = N^(-1+2*d)/q₁ := Initial.wide_sq np qp d
  constructor
  · rw [show Successive.cost A N v q₁ ^ 4 = (Successive.cost A N v q₁ ^ 2)^2 by ring,sq,
      show -1+12*exponent A+20*v = 1+(-1+2*d)*↑(2:ℕ) by unfold d; push_cast; ring,
      Real.rpow_add np 1,Real.rpow_one,Real.rpow_mul_natCast np.le]
    field_simp
  · rw [sq,show -1+6*exponent A+10*v = -1+2*d by unfold d; ring]
    field_simp

end
end CoulombR12.CutDetails
