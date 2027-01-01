import CoulombR12.SmoothDetails.Leg

/-! Identify every zero-pulse vertex of a measured tree with the signed unforced characteristic, including dates below zero. -/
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

open Primitive (path center field_neg leg path_leg)
open scoped Interval

theorem negative {g : ℝ → R3} (Y : RoughLeg (Icc (-a) T) F.base.E g)
    (free : g = 0) (hs : s ∈ Icc (-a) T) (z : s ≤ 0) : Y.v s = Y.v 0 := by
  have y : (∫ r in s..(0:ℝ), F.base.E r (Y.x r) + g r) = ∫ _ in s..(0:ℝ), (0:R3) := by
    apply intervalIntegral.integral_congr_Ioo_of_le z
    intro t ht
    simp only [field_neg F _ ht.2,free,Pi.zero_apply,add_zero]
  rw [←Y.v_equation s hs 0 (center F),intervalIntegral.integral_zero] at y
  exact (sub_eq_zero.mp y).symm

theorem shear_leg {g : ℝ → R3} (Y : RoughLeg (Icc (-a) T) F.base.E g)
    (free : g = 0) (hs : s ∈ Icc (-a) T) :
    path Y s = castPin s (path Y (pin s)) := by
  rcases le_total 0 s with y|y
  · simp [pin,max_eq_left y,castPin,min_eq_right y,path]
  have j : (∫ r in s..(0:ℝ), Y.v r) = (∫ _ in s..(0:ℝ), Y.v 0) :=
    intervalIntegral.integral_congr (by
      intro t ht
      exact negative Y free (uIcc_subset_Icc hs (center F) ht) (ht.2.trans (max_le y le_rfl)))
  rw [←Y.x_equation _ hs _ (center F),intervalIntegral.integral_const,zero_sub,neg_smul] at j
  simp only [path,pin,castPin,max_eq_right y,min_eq_left y,negative Y free hs y]
  exact Prod.ext (by change Y.x s = _; rw [sub_eq_iff_eq_add] at j; rw [j]; abel_nf) rfl

lemma transport {E : RoughSpatialField} (eq : E = Window.canonical F.toDensity)
    (hs : (0:ℝ) ∈ Icc (-a) T) {g : ℝ → R3} (ig : IntegrableOn g (Icc (-a) T))
    (free : g = 0) (h : t ∈ Icc 0 T) (z : PhasePoint) :
    (E.flow hs ig).atPhase z t = F.toDensity.move 0 t z := by
  subst E g
  exact DoubleLaunch.transport F.toDensity F.ha.le hs le_rfl h z

theorem flows (eq : b.B = Window.canonical F.toDensity)
    (free : ∀ v, b.g.force v = 0) (ht : t ∈ Icc (-a) T) :
    b.run p v t = signed F t (b.initial p v) := by
  have u := shear_leg (leg eq p v) (free v) ht
  rw [path_leg,path_leg] at u
  rw [u,signed]
  exact congrArg (castPin t) (transport eq b.reg.origin (b.g.integrable v) (free v)
    ⟨le_max_right ..,max_le ht.2 F.origin.2⟩ (b.initial p v))

end
end CoulombR12.SmoothDetails
