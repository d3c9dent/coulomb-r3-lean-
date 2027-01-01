import CoulombR12.VelocityPath.Wide
import CoulombR12.Primitive.Reach
import CoulombR12.DoubleLaunch.Restrict

/-! Upper and inverse Lipschitz inequalities for unforced legs with the actual negative-time shear. -/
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

def signed (F : FlowData a T) (s : ℝ) (z : PhasePoint) :=
  castPin s (F.toDensity.move 0 (pin s) z)

theorem times (act : Restore.Actual F.base B) (hs : s ∈ Icc (-a) B.t₁) :
    -1 ≤ s ∧ pin s ∈ Icc 0 B.t₁ ∧ pin s ∈ Icc 0 T := by
  have u : pin s ≤ B.t₁ := max_le hs.2 act.ph.nn
  exact ⟨(neg_le_neg (F.haT.trans F.hT)).trans hs.1,
    ⟨le_max_right ..,u⟩,⟨le_max_right ..,u.trans act.stop⟩⟩

theorem shear (h : -1 ≤ s) (z z' : PhasePoint) :
    dist (castPin s z) (castPin s z') ≤ 2*dist z z' := by
  rw [dist_eq_norm,dist_eq_norm,←TreeVolume.Kick.cast_sub]
  exact TreeVolume.cast_one h _

def factor (F : FlowData a T) := 2 * growth F.toDensity

theorem upper (hs : -1 ≤ s) (ht : pin s ∈ Icc 0 T) (z z' : PhasePoint) :
    dist (signed F s z) (signed F s z') ≤ factor F * dist z z' := by
  unfold factor
  rw [mul_assoc]
  exact (shear hs _ _).trans (mul_le_mul_of_nonneg_left
    ((F.toDensity.move_lipschitz F.origin ht).dist_le_mul z z') (by norm_num))

theorem inverse (hs : -1 ≤ s) (ht : pin s ∈ Icc 0 T) (z z' : PhasePoint) :
    dist z z' ≤ factor F * dist (signed F s z) (signed F s z') := by
  unfold factor
  rw [mul_comm 2,mul_assoc]
  apply (VelocityPath.invert F ht).trans
  apply mul_le_mul_of_nonneg_left _ (growth_pos _).le
  rw [dist_eq_norm,dist_eq_norm]
  exact TreeVolume.Kick.shear_gap s _ _ hs

end
end CoulombR12.SmoothDetails
