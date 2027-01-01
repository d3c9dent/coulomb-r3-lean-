import CoulombR12.DeletedGap.Gain
import CoulombR12.CycleFunds.Setup
import CoulombR12.CycleIntegral.Parallel

/-! Recover the signed integer exponent of the full span bound, including triangles. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OccupiedCycle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
open CycleIntegral (Data mult count cut inflate amount toll)
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {r u s t d a T C R : ℝ} {K : Set PhasePoint} {F : FlowData a T}
  {D B η D₁ δ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ}
  {l h b w f v k e g b₁ b₂ b₃ b₄ : V} {Z : V → Motion} {p q J x : V → ℝ}
  {G E : Set (V → ℝ)} {Y M U W₁ Q : ℝ}
open CycleIntegral (Plan orbits localFee)
open CycleRate (coin)
open CycleFunds (volumeCap volume_bound)
open Spread (atom)
open Returns.Chart (Dates Twin)
variable {N L κ ξ : ℝ} {z₁ z₂ : PhasePoint} {S : Threshold W ν}

def spanPrice (C R Q D N η : ℝ) (m : ℕ) := coin C R Q m * N^η * D^((m:ℤ)-4)

lemma standard (w : Circuit V) (cp : 1 ≤ C) (qp : 1 ≤ Q) (rp : 0 < R) (dp : 0 < D)
    (y : M ≤ (localFee V C R + 4) * N^η) :
    mult V (amount V Q D C M) 1 ≤ spanPrice C R Q D N η (Fintype.card V) := by
  have a : 0 < inflate V C := by linarith [CycleIntegral.raised w cp]
  have p : 0 < localFee V C R := mul_pos (by positivity) (CycleLocal.fee_pos rp)
  have q := zero_lt_one.trans_le qp
  have i : 0 < CycleIntegral.count V := by linarith [CycleIntegral.card w]
  have e := CycleBox.price_pos
  have l : 0 < cut V 1 := by unfold cut;positivity
  have f := CycleTime.base_pos (Fintype.card V) l a
  have h := w.size
  rw [spanPrice,CycleRate.coin_eq,CycleIntegral.power w dp,
    show (Fintype.card V:ℤ)-4 = ((Fintype.card V-3:ℕ):ℤ)-1 by omega,
    zpow_sub₀ dp.ne',zpow_natCast,zpow_one]
  unfold mult amount CycleSpeed.cap
  rw [Real.sqrt_one]
  let g := count V^2 * 3 *
    (CycleBox.price^Fintype.card V * (Q^Fintype.card V)^2 *
      (CycleTime.base (Fintype.card V) (cut V 1) (inflate V C)*inflate V C))
  have gp : 0 ≤ g := by unfold g;positivity
  refine le_trans (b:=g * M * D^(Fintype.card V-3) / D) (le_of_eq (by unfold g;ring)) ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left y gp) (by positivity)) dp.le).trans_eq (by unfold g;ring)

lemma bound (w : Circuit V) (cp : 1 ≤ C) (qp : 1 ≤ Q) (rp : 0 < R) (dp : 0 < D)
    (nn : 1 ≤ N^η) :
    mult V (amount V Q D C (toll V C R N η)) 1 ≤
      spanPrice C R Q D N η (Fintype.card V) := by
  have a : 0 < inflate V C := by linarith [CycleIntegral.raised w cp]
  have p : 0 < localFee V C R := mul_pos (by positivity) (CycleLocal.fee_pos rp)
  refine standard w cp qp rp dp ?_
  rw [show toll V C R N η = localFee V C R + 4*N^η by unfold toll localFee allowance;ring]
  nlinarith

end
end CoulombR12.OccupiedCycle
