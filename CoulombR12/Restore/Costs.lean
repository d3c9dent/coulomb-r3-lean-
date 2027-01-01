import CoulombR12.Restore.Paid
import CoulombR12.Restore.Reach

/-! Explicit first-stage and matching costs with a single factor of the path length. -/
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

def baseError (w : Coordinates.Range) (r : ℕ) (η L Y N : ℝ) :=
  R η N + L + N^(-last w r)*Y

def rowFactor (w : Coordinates.Range) (D N : ℝ) :=
  4+8*(bulkK0 w.β:ℝ)+13*width D N

def angleFactor (B : VlasovBackground) (C : ℝ) :=
  3 + Coordinates.gain (2*C)*(2+2*B.L0)*C

def slowFactor (cal : Calibration B) :=
  1+B.L0*radialConstant cal+(2+B.L0)*(2+B.L0*radialConstant cal)

lemma drag_eq (w : Coordinates.Range) (r : ℕ) (N : ℝ) :
    drag (band w r) N = N^(-last w r) := by
  unfold drag band
  rw [show 10*(last w r/10) = last w r by ring]

lemma rowBound (n₀ : 0 < N) (wd : 0 ≤ width D N) (y : 0 ≤ Y) (l : 0 ≤ L)
    (f : rowFactor w D N ≤ G) :
    rowFee w η (band w r) Y D L N ≤ G * baseError w r η L Y N := by
  let E := baseError w r η L Y N
  have np := (Rp η n₀).le
  have p : 0 ≤ N^(-last w r)*Y := by positivity
  have m : R η N ≤ E := le_trans (le_add_of_nonneg_right l) (le_add_of_nonneg_right p)
  have b : 0 ≤ E := np.trans m
  apply le_trans _ (mul_le_mul_of_nonneg_right f b)
  unfold rowFee restFee unitCost rowFactor
  rw [drag_eq]
  have a := mul_le_mul_of_nonneg_left m (show 0 ≤ 1+width D N+2*(bulkK0 w.β:ℝ) by positivity)
  have c : 4*R η N+8*Y*N^(-last w r)+L ≤ 9*E := by
    unfold E baseError
    linarith only [np,p,l]
  linarith only [a,mul_le_mul_of_nonneg_left c wd]

lemma angleBound (B : VlasovBackground) {p : LocalTestParams} (c : 0 ≤ C)
    (m : M₀ ≤ E) (h : hν p N * Y ≤ E) :
    M₀+matchFee B p C M₀ Y N ≤ angleFactor B C * E := by
  have a := mul_le_mul_of_nonneg_left h B.hL0
  have b : 2*M₀+2*(B.L0*Y)*hν p N ≤ (2+2*B.L0)*E := by linarith only [m,a]
  have d : 0 ≤ Coordinates.gain (2*C) := by unfold Coordinates.gain; positivity
  unfold matchFee radiusFee angleFactor
  linarith only [m,h,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b d) c]

lemma gainBound (cal : Calibration B) (q : 1 ≤ G)
    (c : gain B (Centres.massC cal) (Centres.unit cal) ≤ G) :
    gain B (Centres.massC cal * G^4) (Centres.unit cal) ≤ G^5 := by
  have p : 0 ≤ Restoration.multiplier (2*Centres.unit cal+B.L0) := by
    unfold Restoration.multiplier
    positivity [Centres.unit_pos cal,B.hL0]
  rw [pow_succ',mul_comm G]
  apply le_trans _ (mul_le_mul_of_nonneg_left c (pow_nonneg (zero_le_one.trans q) 4))
  have d := sub_nonneg.mpr (one_le_pow₀ (n:=4) q)
  unfold gain
  linarith only [d,mul_nonneg (mul_nonneg p (add_nonneg zero_le_one B.hL0)) d]

end
end CoulombR12.Restore
