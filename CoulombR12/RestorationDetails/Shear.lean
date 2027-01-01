import CoulombR12.Restore.Undo

/-! Sharp inverse shear in the sum norm for an actual restored bridge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RestorationDetails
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

open Restoration (castPin)

/-- Use the sum of two Euclidean norms on both input and output. -/
theorem inverse_shear (s : ℝ) (x y : PhasePoint) :
    ‖x.1-y.1‖ + ‖x.2-y.2‖ ≤ (1+|min s 0|) *
      (‖(castPin s x).1-(castPin s y).1‖ + ‖(castPin s x).2-(castPin s y).2‖) := by
  let z := (castPin s x).1 - (castPin s y).1
  have e : x.1-y.1 = z - min s 0 • (x.2-y.2) := by
    simp only [z,castPin,smul_sub]
    abel
  have b := norm_sub_le z (min s 0 • (x.2-y.2))
  rw [← e,norm_smul,Real.norm_eq_abs] at b
  change _ ≤ (1+|min s 0|)*(‖z‖+‖x.2-y.2‖)
  linarith only [b,mul_nonneg (abs_nonneg (min s 0)) (norm_nonneg z)]

theorem crossings {J : SimpleGraph H.verts}
    (vis : ∀ x y, J.Adj x y → -2 ≤ c.t s(x.val,y.val))
    (close : ∀ x y, J.Adj x y → ¬ c.forest.Adj x y →
      let t := c.t s(x.val,y.val)
      let d := segment P x.val y.val t - segment Q x.val y.val t
      ‖d.1‖ + ‖d.2‖ ≤ C) : Bridges P Q c J (3*C) := by
  intro x y m q
  let t := c.t s(x.val,y.val)
  have l : -2 ≤ t := vis x y m
  have a : |min t 0| ≤ 2 :=
    abs_le.mpr ⟨le_min l (by norm_num),(min_le_right ..).trans (by norm_num)⟩
  have z := (inverse_shear t (history P (pin t) x-history P (pin t) y)
    (history Q (pin t) x-history Q (pin t) y)).trans
    (mul_le_mul (by linarith only [a] : 1+|min t 0| ≤ 3) (close x y m q)
      (by positivity) (by norm_num))
  have vx : dw P Q x y (pin t) = P.vRel x y (pin t) - Q.vRel x y (pin t) := by
    unfold dw dv GroupSystem.vRel; abel
  change ‖dy P Q x y (pin t)‖ + ‖dw P Q x y (pin t)‖ ≤ _
  rw [edge_eq,vx]
  exact z

end
end CoulombR12.RestorationDetails
