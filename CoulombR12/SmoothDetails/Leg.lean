import CoulombR12.SmoothDetails.Signed

/-! Sharp one-leg bound including both the bounded fallback and the negative pin shear, with the factor 2 in the incident weight assumption. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SmoothDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Background
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional
open TreeVolume (spanR boundsR)
open PinMoment (pin)
open Restoration (castPin segment)
open VelocityPath (Smooth errorFee fee_pos Controlled)
open Route (Frame)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T C D Z d M L α β ε s r t χ δ ρ γ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {V : Type u} [Fintype V] [DecidableEq V] {b : Frame V a T} {p : V → RoughPin}
    {σ : V → Fin n} {v y : V} {z z' : PhasePoint}

open Exceptional (domainSize)
open Exceptional.Application (move_bound)

def uniform (F : FlowData a T) (w : Coordinates.Range) :=
  2*(spanR F.base w.β + domainSize F.toDensity (spanR F.base w.β))
def loss (F : FlowData a T) (w : Coordinates.Range) :=
  2*errorFee F w + |uniform F w|

theorem loss_pos (F : FlowData a T) (w : Coordinates.Range) : 0 < loss F w :=
  add_pos_of_pos_of_nonneg (by positivity [fee_pos F w]) (abs_nonneg _)

def grain (N M γ : ℝ) := N^(-(1/2:ℝ)+M/2+2*γ)
def size (N M γ D : ℝ) := min 1 (grain N M γ+D)

theorem min_bound (rn : 0 ≤ r) (dn : 0 ≤ D) (l : t ≤ uniform F w)
    (k : t ≤ 2*errorFee F w * r) : t ≤ loss F w * min 1 (r+D) := by
  have p := fee_pos F w
  rw [mul_min_of_nonneg _ _ (loss_pos ..).le,mul_one]
  unfold loss
  exact le_min (l.trans ((le_abs_self _).trans (le_add_of_nonneg_left (by positivity))))
    (k.trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_right dn) rn (by positivity)))

theorem single (act : Restore.Actual F.base B)
    (bd : Binned.Bound F w A B) (ctrl : Controlled F w A (3*γ) B)
    (hn : 3 ≤ n) (mp : 0 ≤ M) (gp : 0 ≤ γ) (lg : 2 ≤ (n:ℝ)^γ)
    (small : ∀ j, i ≠ j → bulkWeight B T A.A i j ≤ 2*(n:ℝ)^M)
    (dn : 0 ≤ D) (ht : t ∈ Icc (-a) B.t₁) :
    dist (Primitive.phase B i t) (signed F t (history B 0 i)) ≤
      loss F w * size n M γ D := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have g : ∀ j, i ≠ j → bulkWeight B T A.A i j ≤ (n:ℝ)^(M+γ) := by
    intro j ne
    rw [Real.rpow_add np,mul_comm]
    exact (small j ne).trans (mul_le_mul_of_nonneg_right lg (by positivity))
  obtain ⟨l,u,b⟩ := times act ht
  have q := (VelocityPath.smooth act ctrl (add_nonneg mp gp) g) _ u
  have f := shear l (history B (pin t) i) (F.toDensity.move 0 (pin t) (history B 0 i))
  apply min_bound (by unfold grain; positivity) dn
  · have h := move_bound F.toDensity F.origin b
      (VelocityPath.bounded bd hn i (show (0:ℝ) ∈ Icc 0 B.t₁ from ⟨le_rfl,act.ph.nn⟩))
    refine f.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [dist_eq_norm]
    exact (norm_sub_le ..).trans (add_le_add (VelocityPath.bounded bd hn i u) h)
  exact (f.trans (mul_le_mul_of_nonneg_left q (by norm_num))).trans_eq (by
    rw [←mul_assoc]
    unfold grain VelocityTest.radExp
    congr 2;ring)

end
end CoulombR12.SmoothDetails
