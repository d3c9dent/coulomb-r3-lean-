import CoulombR12.Cuts.Peak

/-! Pay for every discarded interaction before taking the maximum on the root side. All speed thresholds are simultaneous. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Cuts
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

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

def budget (A : Graph.Settings) (N v q : ℝ) := Marks.wide N (exponent A + 3*v) q
def diameter (A : Graph.Settings) (N v q : ℝ) := Marks.wide N (2*exponent A + 4*v) q

lemma start (l : 0 < q₁) (u : q₁ ≤ 1) (np : 1 ≤ N) :
    boxScaleP0 N v ≤ budget A N v q₁ := by
  have n₀ := zero_lt_one.trans_le np
  rw [boxScaleP0,←Real.rpow_add n₀]
  refine le_trans ?_ (Marks.split n₀ l u)
  exact Real.rpow_le_rpow_of_exponent_le np (by linarith [ep A] :
    -(1/2:ℝ)+3*v ≤ -(1/2:ℝ)+(exponent A+3*v))

structure Limit (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (C N : ℝ) : Prop where
  n₁ : 1 ≤ N
  pulse : 2*cal.K2 * N^(101*A.ψ/2) ≤ N^exponent A
  room : 2 ≤ N^Scales.maximum w
  pay : C ≤ N^exponent A

theorem limit (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, Limit w cal A C N := by
  have m := (Restore.last_pos w 0).trans (Restore.last_lt w 0)
  filter_upwards [eventually_ge_atTop 1,Repeat.power
    (show 101*A.ψ/2 < exponent A by unfold exponent; linarith [A.pp])
    (show 0 ≤ 2*cal.K2 by positivity [cal.pos2]),
    (tendsto_rpow_atTop m).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (ep A)).eventually (eventually_ge_atTop C)]
    with N i l u p
  exact ⟨i,l,u,p⟩

namespace Limit
variable (g : Limit w cal A C N) (vp : Scales.maximum w ≤ v) (l : 0 < q₁)
include g l

lemma discard :
    impulse cal A N q₁ ≤ Marks.wide N (exponent A) q₁ := by
  have np := zero_lt_one.trans_le g.n₁
  rw [impulse,Restore.allowance,Real.sqrt_eq_rpow,← Real.rpow_mul np.le,
    show 101*A.ψ*(1/2) = 101*A.ψ/2 by ring,Marks.wide]
  exact le_trans (le_of_eq (by ring :
    2*(cal.K2*radius N q₁*N^(101*A.ψ/2)) =
      radius N q₁*(2*cal.K2*N^(101*A.ψ/2))))
    (mul_le_mul_of_nonneg_left g.pulse (Marks.radius_pos np l).le)

include vp

lemma total (u : q₁ ≤ 1) (r : ℕ) :
    R (exponent A) N + impulse cal A N q₁ ≤ N^(-Restore.last w r) * budget A N v q₁ := by
  have np := zero_lt_one.trans_le g.n₁
  have k := Restore.last_lt w r
  refine le_trans (add_le_add (Marks.split (d:=exponent A) np l u) (g.discard l)) ?_
  rw [budget,Marks.wide,Marks.wide,←two_mul,mul_left_comm (2:ℝ),
    mul_left_comm (N^(-Restore.last w r)),← Real.rpow_add np]
  refine mul_le_mul_of_nonneg_left ?_ (Marks.radius_pos np l).le
  refine (mul_le_mul_of_nonneg_right g.room (Real.rpow_nonneg np.le _)).trans ?_
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le g.n₁ (by linarith only [vp,k,Restore.last_pos w r])

lemma result :
    C * budget A N v q₁ ≤ diameter A N v q₁ := by
  have np := zero_lt_one.trans_le g.n₁
  rw [budget,diameter,Marks.wide,Marks.wide,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Marks.radius_pos np l).le
  apply (mul_le_mul_of_nonneg_right g.pay (Real.rpow_nonneg np.le _)).trans
  rw [← Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le g.n₁ (by
    linarith only [vp,Restore.last_lt w 0,Restore.last_pos w 0])

end Limit

end
end CoulombR12.Cuts
