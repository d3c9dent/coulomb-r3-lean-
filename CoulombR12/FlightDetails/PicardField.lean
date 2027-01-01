import CoulombR12.Classical.Window
import CoulombR12.Classical.Construction

/-! Euclidean estimates for a Picard step before the density solves the equation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

open CoulombR3.Section4.InitialWindow
open Box Jet
variable {g : ℝ → PhasePoint → ℝ} {D B : ℝ}

/-- Pointwise operator norm in space, with the supremum taken over all
spatial locations. -/
def size (g : ℝ → PhasePoint → ℝ) (t : ℝ) :=
  ⨆ x, ‖fderiv ℝ (selfField g t) x‖

lemma controls (h : Box R L T g) (l : L ≤ C)
    (j : ∀ r ∈ Icc 0 T, C11.Reg D C (g r)) (ht : t ∈ Icc 0 T) (x : R3) :
    ‖fderiv ℝ (selfField g t) x‖ ≤ size g t :=
  le_ciSup (f:=fun y => ‖fderiv ℝ (selfField g t) y‖)
    (show BddAbove (range fun y => ‖fderiv ℝ (selfField g t) y‖) from
      ⟨C11.fieldBound C R,by rintro _ ⟨y,rfl⟩;exact (C11.field h l j ht).bd y⟩) x

lemma integrable (h : Box R L T g) (l : L ≤ C)
    (j : ∀ r ∈ Icc 0 T, C11.Reg D C (g r)) (tn : 0 ≤ T) :
    IntegrableOn (size g) (Icc 0 T) := by
  have k : ∀ t ∈ Icc 0 T, C11.Reg D (C11.fieldBound C R) (selfField g t) :=
    fun _ ht => C11.field h l j ht
  have jet : CompactJet R L T g := ⟨h.pos,h.cont,h.bd,h.supp⟩
  have c : ContinuousOn (uncurry (selfField g)) (Icc 0 T ×ˢ univ) := by
    rw [selfField_eq]
    exact jet.joint scalarK
  exact sup_integrable tn (C11.joint k c tn)
    (fun _ t => (k _ t).bd)

lemma phase (h : Box R L T g) (l : L ≤ C)
    (j : ∀ r ∈ Icc 0 T, C11.Reg D C (g r)) (ht : t ∈ Icc 0 T) (z w : PhasePoint) :
    ‖lift (vector g t z - vector g t w)‖ ≤ (1+size g t)*‖lift (z-w)‖ := by
  have p := (norm_nonneg _).trans (controls h l j ht 0)
  have a : ‖selfField g t z.1-selfField g t w.1‖ ≤ size g t*‖z.1-w.1‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => ((C11.field h l j ht).df x).hasFDerivWithinAt) (fun x _ => controls h l j ht x)
      convex_univ (mem_univ _) (mem_univ _)
  have b := a.trans (mul_le_mul_of_nonneg_left (fst_le (z-w)) p)
  let e := vector g t z - vector g t w
  calc ‖lift e‖
    _ ≤ ‖e.1‖ + ‖e.2‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [euclidean]
      nlinarith [mul_nonneg (norm_nonneg e.1) (norm_nonneg e.2)]
    _ ≤ ‖lift (z-w)‖ + size g t*‖lift (z-w)‖ := add_le_add (snd_le (z-w)) b
    _ = _ := by ring

end
end CoulombR12.FlightDetails
