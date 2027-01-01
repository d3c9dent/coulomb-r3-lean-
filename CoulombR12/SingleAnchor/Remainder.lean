import CoulombR12.SingleAnchor.Residual
import CoulombR12.Restore.Diameter

/-! Reserve part of the incident-edge estimate for two absolute phase balls at time zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingleAnchor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate R Rp width width_nn)
open Passages Passages.Angles
open Centres (rgt)
open Restore
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L M₁ : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
    {cal : Calibration B}

open Coordinates.Range (Scene Order Branch)
open Restoration (phase_nn fraction)
variable {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n} {V : Set H.verts}
    {x y z : H.verts} {c : Scene H} {ε K η β χ : ℝ}
    (g : Duo w cal A Λ M K d D Z η k b c T V)
    (large : 3 ≤ width D n)
    (h : x ∈ ({y,z} : Set H.verts))
    (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

def lesser (w : Coordinates.Range) (η N : ℝ) := 4*restFee w η N 1

include g in
lemma remainder
    (ne : i₀ ≠ j₀) (l : untouched w B A.A η P i₀ {j₀})
    (r : untouched w B A.A η Q i₀ {j₀}) :
    isolated B P Q i₀ j₀ (lesser w η n) := by
  intro s hs t ht
  have u := sub_copies g.actual g.actual' g.left g.right
    (by simpa using ne : i₀ ∉ ({j₀} : Finset (Fin n))) l r (w.hβγ.trans g.small).le
    g.hn1.le hs ht
  rw [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one] at u
  exact u

include large in
lemma room (w : Coordinates.Range) (η v : ℝ) (a : 0 ≤ Y) (np : 0 < (n:ℝ)) :
    lesser w η n + 4*Restoration.R η n ≤ rowFee w η v Y D 0 n := by
  have x := (by norm_num : (0:ℝ) ≤ 3).trans large
  have v₀ := Restoration.unit_nn η v a n
  have t := (Rp η np).le
  unfold rowFee
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg x (by linarith only [v₀])))
  unfold lesser restFee
  linarith only [t,mul_le_mul_of_nonneg_right large t]

lemma initial (l : err P Q i₀ 0 ≤ 4*Restoration.R η n)
    (r : err P Q j₀ 0 ≤ 4*Restoration.R η n) :
    distE P Q i₀ j₀ 0 ≤ 8*Restoration.R η n := by
  unfold err at l r
  unfold distE dy dw
  exact (add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans (by linarith)

end
end CoulombR12.SingleAnchor
