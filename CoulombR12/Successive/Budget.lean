import CoulombR12.Successive.Boundary

/-! The common tolerance at a mark, including allowances for ordinary cuts and bridges. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Successive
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

variable {G : SimpleGraph H.verts} {root parent child a₁ a₂ : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Cuts (exponent)
variable {i₀ j₀ : Fin n} {z₁ : PhasePoint}
open Restore (residual individual Actual unpaid fieldAt fc rate rate_nn)
def cost (A : Graph.Settings) (N v Q : ℝ) := Marks.wide N (3*exponent A + 5*v) Q

def factor (w : Coordinates.Range) : ℝ := 4*(1+1+2*bulkK0 w.β)+1
lemma factor_pos (w : Coordinates.Range) : 0 < factor w := by unfold factor; positivity

structure Budget (w : Coordinates.Range) (A : Graph.Settings) (N v Q : ℝ) : Prop where
  min : Scales.maximum w ≤ v
  large : 1 ≤ N
  pos : 0 < Q
  top : Q ≤ 1
namespace Budget
variable (r₀ : Budget w A N v q₁)
include r₀

lemma positive : 0 < cost A N v q₁ := Marks.wide_pos (zero_lt_one.trans_le r₀.large) r₀.pos
lemma mono {x : ℝ} (l : x ≤ 3*exponent A + 5*v) : Marks.wide N x q₁ ≤ cost A N v q₁ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r₀.large l)
    (Marks.radius_pos (zero_lt_one.trans_le r₀.large) r₀.pos).le

lemma paid : R (exponent A) N ≤ cost A N v q₁ :=
  (Marks.split (zero_lt_one.trans_le r₀.large) r₀.pos r₀.top).trans
    (r₀.mono (by linarith only [r₀.min,Cuts.ep A,Restore.last_lt w 0,Restore.last_pos w 0]))

lemma start : boxScaleP0 N v ≤ cost A N v q₁ :=
  (Cuts.start (A:=A) r₀.pos r₀.top r₀.large).trans
    (r₀.mono (by linarith only [r₀.min,Cuts.ep A,Restore.last_lt w 0,Restore.last_pos w 0]))

lemma diameter : Cuts.diameter A N v 1 ≤ cost A N v q₁ := by
  refine le_trans ?_ (r₀.mono (x:=2*exponent A+4*v) (by
    linarith only [r₀.min,Cuts.ep A,Restore.last_lt w 0,Restore.last_pos w 0]))
  exact mul_le_mul_of_nonneg_right (by
    unfold Passages.radius
    have := r₀.pos
    have := r₀.top
    gcongr) (Real.rpow_nonneg (zero_le_one.trans r₀.large) _)

lemma impulse (a : Cuts.Limit w cal A C N) : Cuts.impulse cal A N q₁ ≤ cost A N v q₁ :=
  (a.discard r₀.pos).trans (r₀.mono (by
    linarith only [r₀.min,Cuts.ep A,Restore.last_lt w 0,Restore.last_pos w 0]))

lemma sum (a : Cuts.Limit w cal A C N) :
    4*Restore.restFee w (exponent A) N 1 + Cuts.impulse cal A N q₁ ≤
      factor w * cost A N v q₁ := by
  unfold Restore.restFee factor
  rw [add_mul _ 1 (cost A N v q₁),one_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r₀.paid
    (by positivity)) (by norm_num)) (r₀.impulse a)
end Budget

end
end CoulombR12.Successive
