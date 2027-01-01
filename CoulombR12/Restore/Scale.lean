import CoulombR12.Restore.Power

/-! One uniform threshold absorbs all fixed constants and the row length into N raised to the next list exponent. -/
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

def unit (w : Coordinates.Range) (r : ℕ) (N : ℝ) := N^Scales.levels w (r+1)
def loss (B : VlasovBackground) (w : Coordinates.Range) (r : ℕ) :=
  20*((Pruning.cells B:ℝ)+1)*Scales.levels w (r+1)

structure Bound (w : Coordinates.Range) (cal : Calibration B) (r : ℕ)
    (M D N : ℝ) : Prop where
  three : 3 ≤ unit w r N
  small : rowFactor w D N ≤ unit w r N
  angle : angleFactor B (Insertion.constant cal M) ≤ unit w r N
  slow : slowFactor cal ≤ unit w r N
  block : gain B (Centres.massC cal) (Centres.unit cal) ≤ unit w r N
  fast : cal.K2 ≤ unit w r N

theorem threshold (w : Coordinates.Range) (cal : Calibration B) (r : ℕ)
    (M : ℝ) (dp : 0 < D) :
    ∀ᶠ N : ℝ in atTop, Bound w cal r M D N := by
  have v := Scales.pos w (r+1)
  have t : Tendsto (unit w r) atTop atTop := tendsto_rpow_atTop v
  have b := PinMoment.log_budget v
    (show 0 ≤ 4+8*(bulkK0 w.β:ℝ)+13*(100*D) by positivity) 1
  filter_upwards [eventually_ge_atTop (3:ℝ),b,t.eventually (eventually_ge_atTop 3),
    t.eventually (eventually_ge_atTop (angleFactor B (Insertion.constant cal M))),
    t.eventually (eventually_ge_atTop (slowFactor cal)),
    t.eventually (eventually_ge_atTop (gain B (Centres.massC cal) (Centres.unit cal))),
    t.eventually (eventually_ge_atTop cal.K2)] with N h m x y z u l
  refine ⟨x,?_,y,z,u,l⟩
  rw [pow_one,Real.rpow_zero,mul_one] at m
  apply le_trans _ m
  unfold rowFactor Restoration.width
  linarith only [mul_nonneg (show 0 ≤ 4+8*(bulkK0 w.β:ℝ) by positivity)
    (sub_nonneg.mpr (one_lt_log_of_three_le h).le)]

lemma toPower (n₁ : 1 ≤ N) :
    unit w r N * ((unit w r N ^ 5) ^ Pruning.cells B * unit w r N) ≤ N^loss B w r := by
  have h := zero_lt_one.trans_le n₁
  unfold unit
  rw [← Real.rpow_mul_natCast h.le,← Real.rpow_mul_natCast h.le,
    ← Real.rpow_add h,← Real.rpow_add h]
  apply Real.rpow_le_rpow_of_exponent_le n₁
  unfold loss
  norm_num
  linarith only [Scales.pos w (r+1),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Pruning.cells B)) (Scales.pos w (r+1)).le]

lemma level_eq (w : Coordinates.Range) (r : ℕ) (p : 0 ≤ N) :
    Extraction.level N w (r+1) = unit w r N ^ 4 := by
  rw [Extraction.level,unit,← Real.rpow_mul_natCast p]
  congr 1
  norm_num
  ring

lemma gap (p : Scales.Tiny w ε) (hr : r ≤ w.g)
    (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1) :
    loss B w r < last w r / 2 ∧ last w r/2+2*Scales.levels w (r+1) ≤ Scales.maximum w := by
  have l := (slack p hr tiny).2
  have a := last_lt w r
  unfold loss
  constructor <;> linarith only [a,l,Scales.pos w (r+1),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Pruning.cells B)) (Scales.pos w (r+1)).le]

end
end CoulombR12.Restore
