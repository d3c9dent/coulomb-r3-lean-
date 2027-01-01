import CoulombR12.CutDetails.Boundary

/-! Absorb the cut impulse uniformly in the smallest marked speed after the raw estimate. -/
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

/-- This threshold is uniform in the smallest marked speed. -/
def Room (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (N : ℝ) :=
  4*bulkTraceConst B w.β*Real.sqrt (A.A*Real.log N) ≤ N^(exponent A/2)

lemma room (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) :
    ∀ᶠ n : ℕ in atTop, Room w B A n := by
  have cp := bulkTraceConst_pos B w.β
  obtain ⟨n₀,t⟩ := bulk_exists_log_pow_le_rpow (Cuts.ep A) 1
    ((4*bulkTraceConst B w.β)^2*A.A) (by positivity [A.ap])
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h := t n hn
  rw [pow_one,mul_assoc] at h
  unfold Room
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 4*bulkTraceConst B w.β),← Real.sqrt_mul (sq_nonneg _)]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  ring

lemma fits (np : 0 < N) (qp : 0 < q₁) (a : Room w B A N) :
    toll w B A N q₁ ≤ Marks.wide N (exponent A) q₁ := by
  rw [toll,unit,← mul_assoc,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right a (Marks.wide_pos np qp).le).trans_eq
  rw [Marks.wide,Marks.wide,mul_left_comm,← Real.rpow_add np]
  ring_nf

lemma budget (n₁ : 1 ≤ N) (vp : Scales.maximum w ≤ v)
    (qp : 0 < q₁) (qu : q₁ ≤ 1) (a : Room w B A N) (b : 2 ≤ N^Scales.maximum w) (r : ℕ) :
    R v N + toll w B A N q₁ ≤ N^(-Restore.last w r) * Cuts.budget A N v q₁ := by
  have np := zero_lt_one.trans_le n₁
  have k := Restore.last_lt w r
  refine (add_le_add (Marks.split (d:=v) np qp qu) (fits np qp a)).trans ?_
  have h {u : ℝ} (le : u ≤ exponent A + v) :
      Marks.wide N u q₁ ≤ Marks.wide N (exponent A+v) q₁ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n₁ le)
      (Marks.radius_pos np qp).le
  refine (add_le_add (h (le_add_of_nonneg_left (Cuts.ep A).le))
    (h (le_add_of_nonneg_right ((Restore.last_pos w r).trans_le (k.le.trans vp)).le))).trans ?_
  rw [Cuts.budget,Marks.wide,Marks.wide,←two_mul,mul_left_comm (2:ℝ),
    mul_left_comm (N^(-Restore.last w r)),←Real.rpow_add np]
  refine mul_le_mul_of_nonneg_left ?_ (Marks.radius_pos np qp).le
  apply (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg np.le _)).trans
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n₁ (by linarith only [vp,k])

end
end CoulombR12.CutDetails
