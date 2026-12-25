import CoulombR3.Section4.WarmInitial
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Warm
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {A D : Scales} {u₀ v₀ p₀ q₀ x₀ y₀ z₀ : R3} {i j' : Fin 3}
  {g : PhasePoint → ℝ} {h : R3 → ℝ} {U : R3 ≃ₗᵢ[ℝ] R3}


/-- The Euclidean coordinate vectors. -/
def axis (i : Fin 3) : R3 := EuclideanSpace.single i 1

lemma coordinate (i j : Fin 3) : axis i j = if j = i then 1 else 0 :=
  PiLp.single_apply _ _ _ _ _

@[simp] lemma axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  rw [axis,EuclideanSpace.single,PiLp.norm_single,norm_one]

@[simp] lemma axis_left (i : Fin 3) (x : R3) : ⟪axis i,x⟫ = x i := by
  simp [axis,EuclideanSpace.inner_single_left]

@[simp] lemma axis_right (x : R3) (i : Fin 3) : ⟪x,axis i⟫ = x i := by
  rw [real_inner_comm,axis_left]

lemma quad_axis (A : Scales) (i : Fin 3) (x : R3) :
    quad A (x+axis i) - quad A (x-axis i) = 4*x i / (A i)^2 := by
  rw [quad,quad,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [PiLp.add_apply,PiLp.sub_apply,coordinate,ite_true]
    ring
  · intro j _ h
    simp [coordinate,h]
  · simp

lemma quad_symmetric (A : Scales) (x y : R3) :
    quad A (x+y) - quad A (x-y) = quad A (y+x) - quad A (y-x) := by
  rw [add_comm x y,← neg_sub x y]
  simp only [quad,PiLp.neg_apply,neg_sq]

lemma diagonal_entry (U : R3 ≃ₗᵢ[ℝ] R3) (h : ∀ x, quad A (U x) = quad A x)
    (i j : Fin 3) :
    4*(U (axis i)) j/(A j)^2 = 4*(U (axis i)) j/(A i)^2 := by
  have p : (U (axis i)) j = (U.symm (axis j)) i := by
    simpa using U.inner_map_eq_flip (axis i) (axis j)
  rw [← quad_axis]
  conv_lhs => arg 1; arg 2; arg 2; rw [← U.apply_symm_apply (axis j)]
  conv_lhs => arg 2; arg 2; arg 2; rw [← U.apply_symm_apply (axis j)]
  rw [← map_add,← map_sub,h,h,quad_symmetric,quad_axis,p]

theorem maps_axis (ha : ∀ i, 0 < A i) (distinct : Injective A)
    (h : ∀ x, quad A (U x) = quad A x) (i : Fin 3) :
    U (axis i) = (U (axis i) i) • axis i := by
  ext j
  rw [PiLp.smul_apply,smul_eq_mul,coordinate]
  by_cases e : j = i
  · simp [e]
  rw [ite_eq_right e,mul_zero]
  have id := (div_eq_div_iff (pow_pos (ha j) 2).ne' (pow_pos (ha i) 2).ne').mp
    (diagonal_entry U h i j)
  have neq : (A i)^2 ≠ (A j)^2 := fun q =>
    e (distinct ((sq_eq_sq₀ (ha j).le (ha i).le).mp q.symm))
  have eq : 4*U (axis i) j*((A i)^2-(A j)^2) = 0 := by rw [mul_sub,id,sub_self]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr neq))).resolve_left
    (by norm_num)

lemma involution (ha : ∀ i, 0 < A i) (distinct : Injective A)
    (h : ∀ x, quad A (U x) = quad A x) (x : R3) :
    U (U x) = x := by
  have e (i : Fin 3) : U (U (axis i)) = axis i := by
    let c := U (axis i) i
    have d : U (axis i) = c • axis i := maps_axis ha distinct h i
    have p := U.norm_map (axis i)
    rw [d,norm_smul,axis_norm,mul_one,Real.norm_eq_abs] at p
    have q : c*c = 1 := by rw [← sq,← sq_abs,p,one_pow]
    calc
      U (U (axis i)) = U (c • axis i) := congrArg U d
      _ = axis i := by rw [map_smul,d,smul_smul,q,one_smul]
  ext i
  rw [← axis_left i (U (U x)),← e i,U.inner_map_map,U.inner_map_map,axis_left]

end
end CoulombR3.Section4.Warm
