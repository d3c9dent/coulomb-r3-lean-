import CoulombR12.ForceSecant.Pointwise
import CoulombR12.ForceDetails.Star

/-! Integrate the norm, before any summation or cancellation. Each inverse cube is integrable on its own domain. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceSecant
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}

def third (P : GroupSystem n) (S : CharacteristicSample B n Ω) (ω : Ω) (i : Fin n)
    (R : ℝ) (J : Set ℝ) (j : Fin n) :=
  probeSingularIntegral (P.x i) (P.v i) (fun t => S.Y j t ω) (fun t => S.U j t ω) R J 3

theorem integrated (p : IsPhysicalSystem B S ω s P) (rp : 0 < R)
    (l : J ⊆ Icc 0 s) (mj : MeasurableSet J) (e : j ≠ i)
    (cut : ∀ t ∈ J, probeD R (P.v i) (fun u => S.U j u ω) t ≤ ‖P.x i t-S.Y j t ω‖)
    (point : ∀ t ∈ J, ‖actual P i U j t - star P S ω i R j t‖ ≤
      12*u/((n:ℝ)*‖P.x i t-S.Y j t ω‖^3) + 96*D/((n:ℝ)*P.r i j t^3)) :
    error P S ω i U R J j ≤
      12*u*((n:ℝ)⁻¹*third P S ω i R J j) + 96*(D*P.D_int i j J) := by
  obtain ⟨_,_,h₀,h₁,pn,cls⟩ := isPhysical_facts p
  obtain ⟨x,v,y,z⟩ := paths p le_rfl i j
  let q := fun t => ‖P.x i t-S.Y j t ω‖
  have intq : IntegrableOn (fun t => (q t^3)⁻¹) J volume := by
    refine (integrableOn_inv_probeR_singleDomain rp x v y z 3).mono_set ?_
    exact fun t h => ⟨l h,(half_le_self (probeD_pos rp (P.v i) (fun u => S.U j u ω) t).le).trans (cut t h)⟩
  have ir : IntegrableOn (fun t => (P.r i j t^3)⁻¹) J volume := by
    have sep : ∀ t ∈ P.J, P.r i j t ^ 3 ≠ 0 := fun t h =>
      pow_ne_zero _ (P.hsep i j (by rw [cls]) e.symm t h).ne'
    have cr : ContinuousOn (P.r i j) P.J := ((P.hx_cont i).sub (P.hx_cont j)).norm
    refine (((cr.pow 3).inv₀ sep).integrableOn_Icc).mono_set ?_
    simpa [GroupSystem.J,h₀,h₁] using l
  have r1 : IntegrableOn (fun t => (12*u*(n:ℝ)⁻¹)*(q t^3)⁻¹) J volume :=
    intq.const_mul _
  have r2 : IntegrableOn (fun t => (96*D*(n:ℝ)⁻¹)*(P.r i j t^3)⁻¹) J volume :=
    ir.const_mul _
  have e₁ : third P S ω i R J j = ∫ t in J, (q t^3)⁻¹ := by
    unfold third probeSingularIntegral probeRawIntegral
    rw [Set.inter_eq_self_of_subset_left (show J ⊆ {t |
      probeD R (P.v i) (fun t => S.U j t ω) t ≤
        probeR (P.x i) (fun t => S.Y j t ω) t} from fun _ ht => cut _ ht)]
    rfl
  have e₂ : IntegrableOn (fun t => actual P i U j t - star P S ω i R j t) J volume :=
    (actual_int p l).sub (star_int p rp l mj i j).1
  refine (integral_mono_ae e₂.norm (r1.add r2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem mj] with t ht
    simpa only [Pi.add_apply,q,div_eq_mul_inv,mul_inv,mul_assoc] using point t ht
  · rw [integral_add' r1 r2]
    simp only [integral_const_mul,e₁,GroupSystem.D_int,pn]
    exact le_of_eq (by ring)

end
end CoulombR12.ForceSecant
