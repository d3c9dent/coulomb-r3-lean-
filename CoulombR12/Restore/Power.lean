import CoulombR12.Restore.Costs

/-! The marked impulse exponent and the accumulated transfer through all time cells. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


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

theorem slowBound (cal : Calibration B) (q : 1 ≤ G)
    (gc : gain B (Centres.massC cal) (Centres.unit cal) ≤ G)
    (e : 0 ≤ E) (m : M₀ ≤ E) (mv : R₁*Y ≤ E) :
    slowFee B (Centres.massC cal * G^4) (Centres.unit cal) (radialConstant cal * R₁) M₀ Y ≤
      slowFactor cal * ((G^5)^Pruning.cells B * E) := by
  let b := B.L0 * radialConstant cal
  have bp : 0 ≤ b := mul_nonneg B.hL0 (radial_pos cal).le
  have u := mul_le_mul_of_nonneg_left mv bp
  have p := mul_nonneg (Centres.mass_pos cal).le (pow_nonneg (zero_le_one.trans q) 4)
  have g := zero_le_one.trans (one_gain B p (Centres.unit_pos cal).le)
  let Z := (G^5)^Pruning.cells B
  have z : 1 ≤ Z := one_le_pow₀ (one_le_pow₀ q)
  have f := le_mul_of_one_le_left e z
  have s : slowNorm B (Centres.massC cal * G^4) (Centres.unit cal)
      (radialConstant cal * R₁) M₀ Y ≤ (2+b)*(Z*E) := by
    rw [mul_left_comm (2+b)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg g (Pruning.cells B)))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ g (gainBound cal q gc) _) (by positivity))
    unfold b at *
    linarith only [m,u]
  unfold slowFee slowFactor
  unfold b Z at *
  linarith only [m,f,u,mul_le_mul_of_nonneg_left f bp,
    mul_le_mul_of_nonneg_left s (show 0 ≤ 2+B.L0 by positivity [B.hL0])]

lemma fast_power (n₀ : 0 < N) (l v : ℝ) :
    Passages.radius N (N^(-l)) * Real.sqrt (N^(4*v)) = R (l/2+2*v) N := by
  unfold Passages.radius R
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul n₀.le,
    ← Real.rpow_mul n₀.le,← Real.rpow_neg n₀.le,← Real.rpow_sub n₀,← Real.rpow_add n₀]
  congr 1
  ring

lemma fastBound (n₁ : 1 ≤ N)
    (t : last w r/2+2*Scales.levels w (r+1) ≤ η) (k₂ : cal.K2 ≤ G) :
    allowance cal N (N^(-last w r)) (Extraction.level N w (r+1)) ≤ G * R η N := by
  have p := zero_lt_one.trans_le n₁
  rw [allowance,Extraction.level,mul_assoc,fast_power p]
  exact mul_le_mul k₂
    (Real.rpow_le_rpow_of_exponent_le n₁ (add_le_add_right t _)) (Rp _ p).le
    (cal.pos2.le.trans k₂)

end
end CoulombR12.Restore
