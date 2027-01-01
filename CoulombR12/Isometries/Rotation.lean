import CoulombR12.Isometries.Frame

/-! Rotational invariance by uniqueness, and the reversal of velocities and time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Isometries
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {U V : R3 ≃ₗᵢ[ℝ] R3} {I : Initial} {p : PhasePoint → ℝ}
set_option synthInstance.maxSize 8192

def rotate (T : ℝ) (U : R3 ≃ₗᵢ[ℝ] R3) : Frame T where
  U := U
  V := U
  sign := 1
  τ := id
  closed := mapsTo_id _
  interior := mapsTo_id _
  d := hasDerivAt_id
  vel := by simp
  force := by simp

theorem invariant (P : Density T) (h : Invariant (P.f 0)) (ht : t ∈ Icc 0 T) :
    Invariant (P.f t) := by
  intro U z
  exact (congrFun (C11.compare_first P ((rotate T U).first P)
    (funext fun w => (h U w).symm) t ht) z).symm

theorem equivariant (h : Invariant (P.f t)) (U : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    U (selfField P.f t x) = selfField P.f t (U x) :=
  field U U (f:=P.f) (g:=P.f) (s:=t) (t:=t) (fun z => (h U z).symm) x

theorem radial (h : Invariant p) (e : ‖x‖ = ‖y‖) : rho p x = rho p y := by
  let U := (Submodule.span ℝ ({x-y} : Set R3))ᗮ.reflection
  have g : U x = y := Submodule.reflection_sub e
  have f : p ∘ pair U U = p := funext (h U)
  exact (congrArg (fun r => rho r x) f.symm).trans
    ((spatial U U p x).trans (congrArg (rho p) g))

def rev (T : ℝ) : Frame T where
  U := LinearIsometryEquiv.refl ℝ R3
  V := LinearIsometryEquiv.neg ℝ
  sign := -1
  τ := fun t => T-t
  closed := fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  interior := fun _ h => ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩
  d := fun t => (hasDerivAt_id' t).const_sub T
  vel := by intro v; change v = (-1:ℝ) • -v; simp
  force := by intro x; change -x = (-1:ℝ) • x; simp

def flip : PhasePoint ≃L[ℝ] PhasePoint := pair (LinearIsometryEquiv.refl ℝ R3) (LinearIsometryEquiv.neg ℝ)
theorem flip_apply (z : PhasePoint) : flip z = (z.1,-z.2) := rfl
theorem flip_inv (h : Invariant p) : Invariant (p ∘ flip) := by
  intro U z
  change p (U z.1,-U z.2) = p (z.1,-z.2)
  rw [← map_neg]
  exact h U (z.1,-z.2)

end
end CoulombR12.Isometries
