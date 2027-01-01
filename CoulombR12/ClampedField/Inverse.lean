import CoulombR3.Section3.OrbitImplicit

/-! A smooth global inverse for a small Lipschitz perturbation of the identity, also on path space. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → E} {w : F → E}

omit [CompleteSpace E] in
def Close (g : E → E) := ∀ x y, ‖g x - g y‖ ≤ 1/2 * ‖x-y‖

omit [NormedSpace ℝ E] in
lemma bijective (h : Close g) : Bijective (fun x => x - g x) := by
  constructor
  · intro x y a
    have b : x-y = g x-g y := by
      change x - g x = y - g y at a
      rw [sub_eq_sub_iff_sub_eq_sub] at a
      exact a
    have c := h x y
    rw [←b] at c
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
  intro y
  let f := fun x => y + g x
  have q : ContractingWith (show ℝ≥0 from ⟨1/2,by norm_num⟩) f := by
    refine ⟨by change (1:ℝ)/2 < 1;norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    rw [dist_eq_norm,dist_eq_norm]
    simp only [f,add_sub_add_left_eq_sub]
    exact h x z
  exact ⟨q.fixedPoint f,sub_eq_iff_eq_add.mpr q.fixedPoint_isFixedPt.eq.symm⟩

lemma linear_inverse (G : E →L[ℝ] E) (h : ‖G‖ ≤ 1/2) :
    ∃ L : E ≃L[ℝ] E, L.toContinuousLinearMap = ContinuousLinearMap.id ℝ E - G := by
  have b : Close G := by
    intro x y
    rw [←map_sub]
    exact G.le_of_opNorm_le h _
  have z := bijective b
  let L := ContinuousLinearMap.id ℝ E - G
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr z.1)
    (LinearMap.range_eq_top.mpr z.2),rfl⟩

lemma smooth_solution (h : Close g) (m : ContDiff ℝ ∞ g) (f : F → E)
    (n : ContDiff ℝ ∞ f) (e : ∀ x, w x - g (w x) = f x) : ContDiff ℝ ∞ w := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have l : LipschitzWith ⟨1/2,by norm_num⟩ g :=
    LipschitzWith.of_dist_le_mul fun y z => by
      rw [dist_eq_norm,dist_eq_norm];exact h y z
  have dg : ‖fderiv ℝ g (w x)‖ ≤ 1/2 := norm_fderiv_le_of_lipschitz ℝ l
  obtain ⟨L,hL⟩ := linear_inverse _ dg
  have d : HasFDerivAt (fun u => u - g u) L.toContinuousLinearMap (w x) := by
    rw [hL]
    exact (hasFDerivAt_id _).sub ((m.differentiable (by simp)) _).hasFDerivAt
  exact (CoulombR3.Section3.Orbit.recover (u:=w) (D:=L) (x:=x) isOpen_univ
    (contDiff_id.sub m).contDiffOn (bijective h).1.injOn (p:=univ) univ_mem
    (mapsTo_univ _ _) n.contDiffAt (fun a _ => e a) d).1

end
end CoulombR12.ClampedField
