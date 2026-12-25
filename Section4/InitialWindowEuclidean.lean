import CoulombR3.Section4.MeanFieldLocal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


/-- We use the Euclidean phase norm for the explicit constants in (C),
even though the product topology in the evolution equations uses max. -/
abbrev E6 := WithLp 2 PhasePoint
theorem csm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousSMul ℝ E := inferInstance
local instance : ContinuousSMul ℝ E6 := csm E6
def cart : E6 →L[ℝ] PhasePoint :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ R3 R3).toContinuousLinearMap
def lift : PhasePoint →L[ℝ] E6 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ R3 R3).symm.toContinuousLinearMap

@[simp] lemma cart_lift (z : PhasePoint) : cart (lift z) = z := rfl
@[simp] lemma lift_cart (z : E6) : lift (cart z) = z := rfl

lemma euclidean (z : PhasePoint) : ‖lift z‖^2 = ‖z.1‖^2 + ‖z.2‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (lift z)

lemma fst_le (z : PhasePoint) : ‖z.1‖ ≤ ‖lift z‖ :=
  le_of_sq_le_sq (by rw [euclidean]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
lemma snd_le (z : PhasePoint) : ‖z.2‖ ≤ ‖lift z‖ :=
  le_of_sq_le_sq (by rw [euclidean]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
lemma cart_le (z : E6) : ‖cart z‖ ≤ ‖z‖ := max_le (fst_le (cart z)) (snd_le (cart z))
lemma horizontal (u : R3) : ‖lift (u,0)‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [euclidean])

def dn (L : PhasePoint →L[ℝ] ℝ) := ‖L.comp cart‖

lemma dn_nonneg (L : PhasePoint →L[ℝ] ℝ) : 0 ≤ dn L := norm_nonneg _

lemma dn_le (L : PhasePoint →L[ℝ] ℝ) : dn L ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  exact (L.le_opNorm (cart z)).trans (mul_le_mul_of_nonneg_left (cart_le z) (norm_nonneg _))

lemma dn_cont : Continuous dn := by unfold dn; fun_prop

def Slope (g : PhasePoint → ℝ) (C : ℝ) :=
  ∀ z w, ‖g z-g w‖ ≤ C*‖lift (z-w)‖

lemma slope_of_grad (hd : ∀ z, HasFDerivAt g (L₀ z) z)
    (h : ∀ z, dn (L₀ z) ≤ C) : Slope g C := by
  have u (y : E6) : HasFDerivAt (g ∘ cart) ((L₀ (cart y)).comp cart) y :=
    (hd _).comp y cart.hasFDerivAt
  intro z w
  rw [map_sub]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (u y).hasFDerivWithinAt) (fun y _ => h _)
    convex_univ (mem_univ (lift w)) (mem_univ (lift z))

lemma grad_of_slope (hd : HasFDerivAt g (L₀ z) z) (cp : 0 ≤ C) (h : Slope g C) :
    dn (L₀ z) ≤ C := by
  have u : HasFDerivAt (g ∘ cart) ((L₀ z).comp cart) (lift z) :=
    hd.comp (lift z) cart.hasFDerivAt
  refine u.le_of_lipschitz (C:=⟨C,cp⟩) (lipschitzWith_iff_norm_sub_le.mpr ?_)
  intro x y
  have r := h (cart x) (cart y)
  rw [map_sub,lift_cart,lift_cart] at r
  exact r

lemma Slope.space (h : Slope g C) (x y v : R3) :
    ‖g (x,v)-g (y,v)‖ ≤ C*‖x-y‖ := by
  simpa only [Prod.mk_sub_mk,sub_self,horizontal] using h (x,v) (y,v)

end
end CoulombR3.Section4.InitialWindow
