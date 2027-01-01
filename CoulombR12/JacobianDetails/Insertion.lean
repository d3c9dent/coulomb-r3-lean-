import CoulombR12.JacobianDetails.Continuation
import CoulombR12.JacobianDetails.Trace
import CoulombR12.JacobianDetails.Superposition

/-! Insertion in the original scalar convention, with a two-sided log ratio and the coefficient two. -/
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

theorem response (fit : L.Fits a) (old : Bounds L ha A X)
    (reg : (L.matrix ha A).det ≠ 0) (p : 0 ≤ P) (e : 0 ≤ η) (small : X*η ≤ 1/2)
    (hr : r ∈ Icc (0:ℝ) 1) (ok : (L.matrix ha (stage A (boost g) r)).det ≠ 0)
    (bill : Estimate L ha (stage A (boost g) r) g P η (peak L ha (stage A (boost g) r))) :
    peak L ha (stage A (boost g) r) ≤ 2*X*(1+P) := by
  have hy := zero_le_one.trans (attained ha (stage A (boost g) r) fit).1
  have u := forces_le bill hy p e
  have v := resformula fit old reg hr ok ⟨_,u⟩
  apply one_perturbation_response_bound hy _ small
  rw [add_assoc]
  exact v.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (csSup_le ⟨0,Set.mem_insert ..⟩ u)) (zero_le_one.trans old.1))

/-- The response and absolute logarithmic estimates with scalar costs.
No invertibility along the inserted path is assumed. -/
theorem insertion (fit : L.Fits a)
    (reg : (L.matrix ha A).det ≠ 0) (acc : Accelerations g)
    (p : 0 ≤ P) (e : 0 ≤ η) (small : peak L ha A * η ≤ 1/2)
    (bill : ∀ r ∈ Icc (0:ℝ) 1, (L.matrix ha (stage A (boost g) r)).det ≠ 0 →
      Estimate L ha (stage A (boost g) r) g P η (peak L ha (stage A (boost g) r))) :
    let X := peak L ha A
    ∀ r ∈ Icc (0:ℝ) 1,
      let C := stage A (boost g) r
      (L.matrix ha C).det ≠ 0 ∧ peak L ha C ≤ 2*X*(1+P) ∧
      |Real.log (|(L.matrix ha C).det| / |(L.matrix ha A).det|)| ≤ 2*X*(1+P)*η := by
  intro X
  let C := stage A (boost g)
  let d := fun r => |(L.matrix ha (C r)).det|
  let v := fun r => -(∫ t in Icc 0 a, L.diagonal ha (C r) (boost g) t)
  have old := attained ha A fit
  have x : 0 ≤ X := zero_le_one.trans old.1
  have cont : Continuous d :=
    (ContinuousLinearMap.continuous_det.comp (L.matrix_cont ha A (boost g))).abs
  have z : d 0 = |(L.matrix ha A).det| := by
    have zero : C 0 = A := by
      unfold C stage
      apply ContinuousMap.ext
      intro t
      apply ContinuousLinearMap.ext
      intro w
      change A t w + (0:ℝ) • boost g t w = A t w
      rw [zero_smul,add_zero]
    unfold d; rw [zero]
  have zp : 0 < d 0 := z.symm ▸ abs_pos.mpr reg
  have hδ : 0 ≤ 2*X*(1+P)*η := by positivity
  have der : ∀ r ∈ Icc (0:ℝ) 1, 0 < d r →
      |v r| ≤ 2*X*(1+P)*η ∧ HasDerivAt (fun s => Real.log (d s)) (v r) r := by
    intro r hr good
    have ok := abs_pos.mp good
    have bound := bill r hr ok
    have b := response fit old reg p e small hr ok bound
    obtain ⟨i,j⟩ := L.detformula ha fit A (boost g) (boost_trace acc) r ok
    obtain ⟨p₀,h₀,c⟩ := bound
    refine ⟨?_,j⟩
    unfold v
    rw [abs_neg,mul_comm _ η]
    exact (c.trace (zero_le_one.trans (attained ha (C r) fit).1) i).trans
      (mul_le_mul_of_nonneg_left b e)
  intro r hr
  obtain ⟨a,b⟩ := log_ratio hδ cont zp der r hr
  have ok := abs_pos.mp a
  rw [z] at b
  exact ⟨ok,response fit old reg p e small hr ok (bill r hr ok),
    b.trans (mul_le_of_le_one_right hδ hr.2)⟩

end
end CoulombR12.JacobianDetails
