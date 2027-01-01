import CoulombR12.Successive.Entry
import CoulombR12.Successive.Flight

/-! Freeze the parent at its initial phase even if the other history has a shorter prefix. -/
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
open Restoration (edge_cross Bridges)
variable {t' : Pins.Times n} {ρ' : H.verts → ℝ} {p : Scales.Tiny w ε}
    (v₀ : Uniform p F cal₀ A Λ M K d D Z (exponent A) k n)
    (h : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (h' : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc')
    (f : Response.Record w F.base A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w F.base A M K d Z k b r hn hc' q t' ρ' U Y₀ o)
    (pr : Priority G root parent child tags weak)

variable (sd : SectionData (h.twin h') F.base A G (q.scene r t ρ U Y₀) (q.scene r t' ρ' U Y₀)
      tags weak (left G root tags weak) (C*boxScaleP0 n v))
variable (cut : Cut (h.twin h') F.base A G (q.scene r t ρ U Y₀) (q.scene r t' ρ' U Y₀)
       tags weak root parent child v C C₀)
    (cap : Cuts.Limit w cal₀ A (Restore.finalCost w F.base Z k b C C₀) n)
    (sc : Budget w A n v q₁)


variable (tag : Marks.marked F.base A.ψ (labels hn hc s(parent.val,child.val)))
    (tag' : Marks.marked F.base A.ψ (labels hn hc' s(parent.val,child.val)))
    (speed : q₁ ≤ (labels hn hc s(parent.val,child.val)).initialScale)
    (speed' : q₁ ≤ (labels hn hc' s(parent.val,child.val)).initialScale)

def Comparison (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (P Q : GroupSystem n) (i : Fin n) (C C₀ v q₁ : ℝ) :=
  let r := cost A n v q₁
  Stays P Q i (swing w B C C₀*r) ∧
  ‖history P 0 i - history Q 0 i‖ ≤ swing w B C C₀*r ∧
  ∀ t ∈ Icc 0 P.t₁, ‖history P t i - B.Φ t (history Q 0 i)‖ ≤ freeze w B C C₀*r

include v₀ f g cut cap sc tag tag' speed speed'

theorem compare (hm : 1 ≤ M) (sm : Small w cal₀ M D Z k b n) (cc : 0 ≤ C) (cp : 0 ≤ C₀) :
    Comparison w F.base A P Q parent C C₀ v q₁ := by
  obtain ⟨s,hs,a⟩ := enter v₀ h h' f g cut cap sc hm sm cc cp
  have ne : parent.val ≠ child.val := fun x => cut.step.1.ne (Subtype.ext x)
  have b := paid_both v₀ h h' tag tag' cap sc ne speed speed'
  have t₁ : duration P Q ≤ F.base.T := (min_le_left ..).trans h.data.stop
  have e : 0 ≤ factor w * cost A n v q₁ := mul_nonneg (factor_pos w).le sc.positive.le
  have stay : Stays P Q parent (swing w F.base C C₀ * cost A n v q₁) := by
    intro t ht
    have p := Restore.rate_nn F.base
    apply (Restore.transfer (h.twin h') t₁ e b hs ht).trans
    rw [swing,mul_assoc,add_mul]
    apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right p
      (Restoration.apart (t₁.trans F.base.hT_le_one) hs ht))) (add_le_add a le_rfl)
      (add_nonneg (Restoration.phase_nn ..) e) (Real.exp_pos _).le
  have start : ‖history P 0 parent - history Q 0 parent‖ ≤ swing w F.base C C₀ * cost A n v q₁ := by
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (stay 0 ⟨le_rfl,(h.twin h').ha⟩)
  refine ⟨stay,start,?_⟩
  intro t ht
  have u := flight (Restore.actual h) (paid_one v₀ h tag cap sc ne speed) (history Q 0 parent) ht
  rw [freeze,mul_right_comm,add_mul]
  exact u.trans (mul_le_mul_of_nonneg_right (add_le_add start le_rfl) (Real.exp_pos _).le)

end
end CoulombR12.Successive
