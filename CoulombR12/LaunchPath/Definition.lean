import CoulombR12.PathTriple.Bounds

/-! An iterated nonnegative integral over every edge time and every internal phase. Each adjacent pair retains its own admitting tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (raw raw_m edge edge_m mass)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E A B : ℝ}
open PairIntegral (sep)
abbrev Bins (n : ℕ) (C : ℝ) := List (Bin n C)
abbrev Test := PhasePoint → ℝ → Prop

variable (b₀ : Rules F C n) (i j k : Bin n C)

def terminal (k : Bin n C) : Bins n C → Bin n C
  | [] => k
  | h::_ => h

/-- The tail is stored in reverse order for integration from the final
vertex back to the fixed third edge. P transmits the next admissibility
test to its predecessor. No restrictions between adjacent tests are lost. -/
def integrate (x : PhasePoint) : Bins n C → PhasePoint → Test → ℝ≥0∞
  | [], w, P => PathTriple.total (Icc (-a) T) (fun y z s t v =>
      if P z v then PathTriple.path b₀ i j k x w y z s t v else 0)
  | h::l, w, P => ∫⁻ z, ∫⁻ v in Icc (-a) T,
      if P z v then
        integrate x l z (fun y t => admitted b₀ (terminal k l) h y z w t v) * edge F h z w v
      else 0

/-- The list here is in path order, starting with edge number three.
The two first radii and speeds remain arbitrary. -/
def cost (x w : PhasePoint) (l : Bins n C) :=
  match l with
  | [] => PairIntegral.cost (Icc (-a) T) (PathPair.on_path b₀ i j x w)
  | h::r => integrate b₀ i j h x r.reverse w (fun _ _ => True)

def coefficient (F : FlowData a T) (C E : ℝ) (m : ℕ) :=
  max (PathPair.fee F C E) (PathTriple.price F C * (max 1 (mass F C))^m)

lemma coefficient_nn (F : FlowData a T) (cp : 1 ≤ C) (E : ℝ) (m : ℕ) :
    0 ≤ coefficient F C E m :=
  (PathPair.fee_nn F cp E).trans (le_max_left ..)

lemma start (x w : PhasePoint) (P : Test) :
    integrate b₀ i j k x [] w P ≤ ENNReal.ofReal (PathTriple.price F C * pay n) := by
  refine le_trans ?_ (PathTriple.three b₀ i j k x w)
  rw [integrate]
  refine PathTriple.mono (fun _ _ _ _ _ => ?_) _
  split
  · exact le_rfl
  exact bot_le

end
end CoulombR12.LaunchPath
