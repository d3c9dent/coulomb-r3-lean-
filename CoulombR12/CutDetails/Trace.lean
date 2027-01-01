import CoulombR12.PrefixCuts.Retain
import CoulombR12.RestorationDetails.Comparison

/-! Physical trace with the exact cut exponent and a single square root of log N. -/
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
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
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

/-- Keep the square root of the weight. The parameter q is one on an
ordinary crossing, or a lower speed bound for a discarded mark. -/
def unit (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (N q : ℝ) :=
  bulkTraceConst B w.β * Real.sqrt (A.A*Real.log N) * Marks.wide N (exponent A/2) q

lemma unit_eq (n₁ : 1 ≤ N) (qp : 0 < q₁) :
    unit w B A N q₁ =
      bulkTraceConst B w.β * Real.sqrt (A.A*Real.log N*(N^exponent A/q₁)/N) := by
  have n₀ := zero_lt_one.trans_le n₁
  have lp := Real.log_nonneg n₁
  rw [Real.sqrt_div (by positivity [A.ap]),Real.sqrt_mul
    (show 0 ≤ A.A*Real.log N by positivity [A.ap]),Real.sqrt_div (by positivity),
    Real.sqrt_eq_rpow (N^exponent A),← Real.rpow_mul n₀.le,
    show exponent A * (1/2) = exponent A / 2 by ring]
  unfold unit Marks.wide Passages.radius
  ring

lemma unit_nn (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (n₁ : 1 ≤ N) (qp : 0 < q₁) : 0 ≤ unit w B A N q₁ := by
  rw [unit_eq n₁ qp]
  positivity [bulkTraceConst_pos B w.β]

lemma impulse (h : Prepared w cal A Λ β d M ε D Z r H hn hc)
    (ne : i₀ ≠ j₀) (qp : 0 < q₁)
    (low : bulkWeight P B.T A.A i₀ j₀ ≤ (n:ℝ)^exponent A/q₁)
    (ht : s ∈ Icc 0 P.t₁) :
    P.I_int i₀ j₀ (Icc 0 s) ≤ unit w B A n q₁ := by
  obtain ⟨Ω,meas,S,o,s₁,y⟩ := h.input.prior.data
  have e := y.physical.2.2.2.1
  subst s₁
  obtain ⟨_,groups,_⟩ := y.bulk
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply (localPair_trace_of_bulk y.physical hn A.ap groups ne ht).2.trans
  rw [h.data.size,unit_eq n₁ qp]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low
      (mul_nonneg A.ap.le (Real.log_nonneg n₁))) (Nat.cast_nonneg n)))
        (bulkTraceConst_pos B w.β).le

end
end CoulombR12.CutDetails
