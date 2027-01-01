import CoulombR12.DirichletDetails.Nonzero

/-! Condition (D) in terms of the field of the given classical solution. Equality holds for the whole set of Rayleigh quotients, not only for the sign of its infimum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.DirichletDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped Interval RealInnerProductSpace
open Directional
variable {a b t T : ℝ} {y u : ℝ → R3} {P : Density T} {Q : Tower.First T}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.J selfField

def lower (Q : Tower.First T) (t : ℝ) (w : R3) : ℝ :=
  ⨅ x : R3, ⟪w,fderiv ℝ (selfField Q.f t) x w⟫

def formIntegral (Q : Tower.First T) (y : ℝ → R3) : ℝ :=
  ∫ t in (0:ℝ)..T, (‖deriv y t‖^2 + lower Q t (y t))

def ratios (Q : Tower.First T) : Set ℝ :=
  {r | ∃ y : ℝ → R3, Dirichlet T y ∧ (∃ t ∈ Icc 0 T, y t ≠ 0) ∧
    r = formIntegral Q y / (∫ t in (0:ℝ)..T, ‖deriv y t‖^2)}

def c (Q : Tower.First T) : ℝ := sInf (ratios Q)

theorem lower_eq (e : P.f = Q.f) (ht : t ∈ Icc 0 T) (w : R3) :
    lower Q t w = m P t w := by
  unfold lower
  rw [←e]
  exact iInf_congr fun x => by rw [(P.de t ht x).fderiv];rfl

theorem action_eq (tn : 0 ≤ T) (e : P.f = Q.f)
    (h : EqOn y (path u) (Icc 0 T))
    (d : deriv y =ᵐ[volume.restrict (Icc 0 T)] u) :
    formIntegral Q y = action P u T := by
  apply intervalIntegral.integral_congr_ae_restrict
  have r : Ι (0:ℝ) T ⊆ Icc 0 T := by rw [uIoc_of_le tn];exact Ioc_subset_Icc_self
  filter_upwards [ae_restrict_of_ae_restrict_of_subset r d,
    ae_restrict_mem measurableSet_uIoc] with t hd ht
  rw [hd,h (r ht),lower_eq e (r ht)]
  rfl

theorem ratios_eq (tn : 0 ≤ T) (e : P.f = Q.f) : ratios Q = quotients P T := by
  ext r
  constructor
  · rintro ⟨y,h,z,rfl⟩
    obtain ⟨q,p⟩ := reconstruct tn h
    exact ⟨deriv y,q,(nonzero tn h).mp z,by rw [action_eq tn e p.symm EventuallyEq.rfl];rfl⟩
  rintro ⟨u,h,k,rfl⟩
  have a := primitive tn h
  refine ⟨path u,a,(nonzero tn a).mpr (by rwa [kinetic_eq tn h.int]),?_⟩
  change _ = formIntegral Q (path u) / kinetic (deriv (path u)) T
  rw [action_eq tn e (Set.eqOn_refl _ _) (derivative h.int tn),kinetic_eq tn h.int]

theorem constant_eq (tn : 0 ≤ T) (e : P.f = Q.f) : c Q = Directional.constant P T :=
  congrArg sInf (ratios_eq tn e)

end
end CoulombR12.DirichletDetails
