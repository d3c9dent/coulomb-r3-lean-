import CoulombR12.PrefixCuts.Entry
import CoulombR12.PrefixCuts.Price

/-! The common-time diameter and the estimate against a single field flight on the whole first prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixCuts
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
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
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Cuts (exponent)
open Successive
open PrefixVolume (Presented)
open FixedCoordinates (Prepared)
set_option maxRecDepth 4096

open Restoration (edge_cross Bridges)
variable {t' : Pins.Times n} {ρ' : H.verts → ℝ} {p : Scales.Tiny w ε}
    (v₀ : BridgeEstimates.Bounds p cal₀ A Λ β M K d D Z (exponent A) k n)
    (h : Prepared w cal₀ A Λ β d M ε D Z r H hn hc)
    (h' : Prepared w cal₀ A Λ β d M ε D Z r H hn hc')
    (f : Response.Record w B A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w B A M K d Z k b r hn hc' q t' ρ' U Y₀ o)
    (pr : Priority G root parent child tags weak)

variable (cut : Transition (h.twin h') B A G (q.scene r t ρ U Y₀) (q.scene r t' ρ' U Y₀)
       tags weak root parent child v C C₀)
    (cap : Cuts.Limit w cal₀ A (Restore.finalCost w B Z k b C C₀) n)
    (sc : Budget w A n v q₁)


variable (tag : Marks.marked B A.ψ (labels hn hc s(parent.val,child.val)))
    (tag' : Marks.marked B A.ψ (labels hn hc' s(parent.val,child.val)))
    (speed : q₁ ≤ (labels hn hc s(parent.val,child.val)).initialScale)
    (speed' : q₁ ≤ (labels hn hc' s(parent.val,child.val)).initialScale)

include v₀ f g cut cap sc tag tag' speed speed'

theorem compare (hm : 1 ≤ M) (sm : Small w cal₀ M D Z k b n) (cc : 0 ≤ C) (cp : 0 ≤ C₀) :
    Comparison w B A P Q parent C C₀ v q₁ := by
  obtain ⟨s,hs,a⟩ := enter v₀ h h' f g cut cap sc hm sm cc cp
  have ne : parent.val ≠ child.val := fun x => cut.step.1.ne (Subtype.ext x)
  have b := paid_both v₀ h h' tag tag' cap sc ne speed speed'
  have t₁ : duration P Q ≤ B.T := (min_le_left ..).trans h.data.stop
  have e : 0 ≤ factor w * cost A n v q₁ := mul_nonneg (factor_pos w).le sc.positive.le
  have stay : Stays P Q parent (swing w B C C₀ * cost A n v q₁) := by
    intro t ht
    have p := Restore.rate_nn B
    apply (Restore.transfer (h.twin h') t₁ e b hs ht).trans
    rw [swing,mul_assoc,add_mul]
    apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right p
      (Restoration.apart (t₁.trans B.hT_le_one) hs ht))) (add_le_add a le_rfl)
      (add_nonneg (Restoration.phase_nn ..) e) (Real.exp_pos _).le
  have start : ‖history P 0 parent - history Q 0 parent‖ ≤ swing w B C C₀ * cost A n v q₁ := by
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (stay 0 ⟨le_rfl,(h.twin h').ha⟩)
  refine ⟨stay,start,?_⟩
  intro t ht
  have u := flight (BridgeEstimates.actual_prefix h) (paid_one v₀ h tag cap sc ne speed) (history Q 0 parent) ht
  rw [Successive.freeze,mul_right_comm,add_mul]
  exact u.trans (mul_le_mul_of_nonneg_right (add_le_add start le_rfl) (Real.exp_pos _).le)

end
end CoulombR12.PrefixCuts
