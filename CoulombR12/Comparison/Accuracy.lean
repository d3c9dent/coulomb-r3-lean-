import CoulombR12.Comparison.Witness

/-! Convert the physical comparison accuracy and a true meeting to the required rough contact at the original width. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}

theorem accuracy (cp : 1 ≤ C) :
    ∀ᶠ N : ℝ in atTop, 3*error N ≤ Jump.width C N := by
  filter_upwards [Route.constants 3 (by norm_num)
    (by norm_num : -(0.1:ℝ) < -(1/20:ℝ)),eventually_gt_atTop (0:ℝ)] with N h n
  rw [Jump.width,Tree.radius_eq n]
  exact h.trans (le_mul_of_one_le_left (by positivity) cp)

theorem close {X Y Z W : R3} (l : dist X Z ≤ error N)
    (r : dist Y W ≤ error N) (t : dist Z W ≤ error N)
    (e : 3*error N ≤ Jump.width C N) : dist X Y ≤ Jump.width C N := by
  rw [_root_.dist_comm] at r
  exact (dist_triangle X Z Y).trans ((add_le_add l ((dist_triangle Z W Y).trans
    (add_le_add t r))).trans (by linarith only [e]))

def Encounters (F : FlowData a T) (u₀ : Graph.Settings) (B : GroupSystem n) :=
  ∀ i j, i ≠ j → (n:ℝ)^(-Monitor.α₀) ≤ bulkWeight B F.base.T u₀.A i j →
    ∃ t ∈ Icc 0 B.t₁, dist (B.x i t) (B.x j t) ≤ error n

theorem of_values {w : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w hn hc x)
    (r : Encounters F u₀ B) (ne : i ≠ j)
    (p : (n:ℝ)^(-Monitor.α₀) ≤ Graph.values F.base u₀ (labels hn hc) s(i,j)) :
    ∃ t ∈ Icc 0 B.t₁, dist (B.x i t) (B.x j t) ≤ error n :=
  r i j ne (p.trans_eq ((Graph.reads h.setup.toSetup (B:=F.base) h.first.mem.2 u₀ hn hc)
    i j ne).symm)


end
end CoulombR12.Comparison
