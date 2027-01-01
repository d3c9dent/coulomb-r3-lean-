import CoulombR12.JacobianDetails.Rows

/-! An exact response estimate using the supremum over scalar input columns of the integrated one-norm of the force. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.JacobianDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V} {P η X Y r : ℝ}

theorem superposition (h : Bounds L ha A X) (g : Force a V) {z : ℝ → State n}
    (iz : IntegrableOn z (Icc 0 a)) {t : ℝ} (ht : t ∈ Icc 0 a) (j : V) (b : Bool)
    (d : Fin 3) (hr : |r| ≤ 1) :
    |channel j b d (∫ v in Icc 0 a, L.green ha A t v (r • curve ha (boost g) v (z v)))| ≤
      X*∫ v in Icc 0 a, total ha g z v := by
  have m := L.green_int ha A ((on_apply (cont_curve ha (boost g)).continuousOn iz).smul r) t
  rw [←Real.norm_eq_abs,←integral_const_mul]
  refine (le_of_eq (congrArg norm ((channel j b d).integral_comp_comm m).symm)).trans ?_
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((channel j b d).integrable_comp m).norm ((total_int ha g iz).const_mul X)
  filter_upwards [L.off_ae] with v hv
  rw [Real.norm_eq_abs]
  exact impulse h hv ht g z j b d hr

def forces (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (g : Force a V) :=
  insert (0:ℝ) {s | ∃ u, L.off a u ∧ ∃ i k,
    s = ∫ t in Icc 0 a, total ha g (L.column ha A u i (basis k)) t}

theorem forces_le (s : Estimate L ha A g P η Y) (hy : 0 ≤ Y) (hp : 0 ≤ P) (he : 0 ≤ η) :
    ∀ z ∈ forces L ha A g, z ≤ P+η*Y := by
  obtain ⟨p,h,c⟩ := s
  rintro z (rfl|⟨u,hu,i,k,rfl⟩)
  · positivity
  exact c.column hy _ hu i k

theorem resformula (fit : L.Fits a) (old : Bounds L ha A X) (reg : (L.matrix ha A).det ≠ 0)
    (hr : r ∈ Icc (0:ℝ) 1) (ok : (L.matrix ha (stage A (boost g) r)).det ≠ 0)
    (bb : BddAbove (forces L ha (stage A (boost g) r) g)) :
    peak L ha (stage A (boost g) r) ≤ X*(1+sSup (forces L ha (stage A (boost g) r) g)) := by
  let C := stage A (boost g) r
  let S := sSup (forces L ha C g)
  have h0 : 0 ≤ S := le_csSup bb (Set.mem_insert ..)
  have px := zero_le_one.trans old.1
  apply Bounds.peak_le
  refine ⟨one_le_mul_of_one_le_of_one_le old.1 (le_add_of_nonneg_right h0),?_⟩
  intro u hu i k t ht j b d
  let z := L.column ha C u i (basis k)
  have iz : IntegrableOn z (Icc 0 a) := L.green_int_time ha C u (fire i (basis k))
  have prior := old.2 u hu i k t ht j b d
  have eq := L.resolvent_formula ha A (boost g) fit reg r ok (fire i (basis k)) ht
    (Ioo_subset_Icc_self hu.1)
  have delta : |channel j b d (z t) - channel j b d (L.column ha A u i (basis k) t)| ≤ X*S := by
    rw [←map_sub]
    change |channel j b d (L.green ha C t u (fire i (basis k)) -
      L.green ha A t u (fire i (basis k)))| ≤ X*S
    rw [eq]
    exact (superposition old g iz ht j b d (r:=r) (by rw [abs_of_nonneg hr.1]; exact hr.2)).trans
      (mul_le_mul_of_nonneg_left (le_csSup bb (Or.inr ⟨u,hu,i,k,rfl⟩)) px)
  have tri (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa using abs_sub_le x y 0
  refine (tri _ _).trans ((add_le_add delta prior).trans_eq ?_)
  change X*S+X = X*(1+S)
  ring

end
end CoulombR12.JacobianDetails
