import CoulombR12.ChordFlight.Cycle
import CoulombR12.ChordFlight.Fixed
import CoulombR12.RepeatPins.Shot

/-! Sharp displacement from the product scale at a non-slow pin or actual chord hit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordData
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
open Restoration (R Rp err distE)
open Restore (untouched Actual restFee)
open VelocityPath (Smooth errorFee gap)
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}
open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
open ChordFlight (PinsAt mem spoke_name spoke_adj idx_ne)
open IntervalVolume (Plain)
open CoulombR3.Section4.Marginal (Free)
open TreeVolume (here)
open VelocityTest (lag)
open RepeatPins (orient orient_time)
variable {x₁ : Free n} {w₀ : Monitor.Targets} {J₀ m₁ : ℕ} {G : SimpleGraph (Fin n)}
    {q e : RoughPin} {r D₁ C₁ : ℝ} {I₀ : Full n}

def slow (N : ℝ) := N^(-(0.00005:ℝ))
def floorV (N : ℝ) := N^(-(0.0001:ℝ))
def sharp (N : ℝ) := N^(-(0.4998:ℝ))

lemma sharp_pos (p : 0 < (n:ℝ)) : 0 < sharp n := Real.rpow_pos_of_pos p _
lemma slow_pos (p : 0 < (n:ℝ)) : 0 < slow n := Real.rpow_pos_of_pos p _
lemma floor_pos (p : 0 < (n:ℝ)) : 0 < floorV n := Real.rpow_pos_of_pos p _

lemma bound (nn : 1 ≤ (n:ℝ)) (dp : d ≤ 1/100000) (base : (n:ℝ)^(-Monitor.α₀) ≤ r) :
    Pins.scaleBudget n d r ≤ sharp n * floorV n := by
  have np := zero_lt_one.trans_le nn
  unfold Pins.scaleBudget sharp floorV
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos np _) base
      (show (-1/2:ℝ) ≤ 0 by norm_num)) (by positivity : 0 ≤ (n:ℝ)^(-1/2+d))) ?_
  rw [←Real.rpow_mul np.le,←Real.rpow_add np,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le nn
  unfold Monitor.α₀
  linarith

lemma strong (nn : 1 ≤ (n:ℝ)) : Fan.inner n ≤ sharp n * floorV n := by
  rw [sharp,floorV,←Real.rpow_add (zero_lt_one.trans_le nn)]
  exact Real.rpow_le_rpow_of_exponent_le nn (by norm_num [Fan.γ₀])

lemma weaker (nn : 1 ≤ (n:ℝ)) : Fan.inner n ≤ here n ^ 2 := by
  rw [here,←Real.rpow_mul_natCast (zero_le_one.trans nn)]
  exact Real.rpow_le_rpow_of_exponent_le nn (by norm_num [Fan.γ₀])

lemma strong_at (nn : 1 ≤ (n:ℝ)) (u : P.r i l t * P.qScale i l t ≤ sharp n * floorV n)
    (b : floorV n ≤ ‖P.vRel i l t‖) : P.r i l t ≤ sharp n := by
  have h : floorV n ≤ P.qScale i l t :=
    le_min (Real.rpow_le_one_of_one_le_of_nonpos nn (by norm_num))
      ((b.trans (le_add_of_nonneg_left (show 0 ≤ P.r i l t from norm_nonneg _))).trans
        (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))))
  exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans u)
    (floor_pos (zero_lt_one.trans_le nn))

lemma price_at (pt : ForceTree.Point F A hn hc i l s d)
    (dp : d ≤ 1/100000) (hs : s ∈ Icc 0 P.t₁) :
    P.r i l s * P.qScale i l s ≤ sharp n * floorV n := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have z := pt.scale.trans (bound nn dp pt.present)
  simp only [Pins.scaleAt] at z
  rw [max_eq_left hs.1,min_eq_left hs.2] at z
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,l) (by simpa using pt.ne)) with b|b
  · rwa [b.1,b.2] at z
  rwa [b.1,b.2,P.r_symm l i,P.qScale_symm l i] at z

end
end CoulombR12.ChordData
