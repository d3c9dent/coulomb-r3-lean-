import CoulombR12.Passages.Cells
import CoulombR12.Passages.Integrals

/-! The bounds in encounter:cellmass apply to arbitrary measurable
subsets, including sets which meet each cell several times. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
variable {T L N Q C D A M R G p q a b s t u η ε τ ℓ r d : ℝ} {P : IsolatedPair}
    {m n k : ℕ} {E I : Set ℝ}

variable {f : ℝ → ℝ} {c : ℝ}

def cost (T ℓ c : ℝ) (k : ℕ) := (count T ℓ : ℝ)*((c/2)^k)⁻¹
lemma cost_pos (T ℓ : ℝ) (cp : 0 < c) (k : ℕ) : 0 < cost T ℓ c k := by
  unfold cost count
  positivity

structure LocalLaw (N Q : ℝ) (f : ℝ → ℝ) (s T ℓ c : ℝ) : Prop extends Trace N Q f s where
  st : s ≤ T
  lp : 0 < ℓ
  cp : 0 < c
  cu : c ≤ 1
  low : Lower Q c f s ℓ

namespace LocalLaw
variable (H : LocalLaw N Q f s T ℓ c)
include H

theorem cutoff (pp : 0 < p) (me : MeasurableSet E) (sub : E ⊆ Icc 0 s)
    (cut : ∀ t ∈ E, p ≤ f t) :
    (∫ t in E, (N*f t^3)⁻¹) ≤ cost T ℓ c 3 * (N*p^2*Q)⁻¹ ∧
    (∫ t in E, (N*f t^2)⁻¹) ≤ 2 * cost T ℓ c 2 * pulseTheta N p Q * Q := by
  have np := H.count
  have nn (k : ℕ) (t : ℝ) (b : t ∈ E) : 0 ≤ (N*f t^k)⁻¹ := by positivity [H.pos t (sub b)]
  have rad := on_cell H.toTrace H.low H.cu H.cp sub cut
  constructor
  · rw [cost,mul_assoc]
    refine sum_over_cells H.st H.lp me sub ((H.integrable 3).mono_set sub) (nn 3) (fun k => ?_)
    obtain ⟨τ,u,j⟩ := rad k
    exact H.cubic u pp (half_pos H.cp) (me.inter measurableSet_Icc)
      (inter_subset_left.trans sub) j
  · refine (sum_over_cells H.st H.lp me sub ((H.integrable 2).mono_set sub) (nn 2)
      (C := 2/(c/2)^2*pulseTheta N p Q*Q) (fun k => ?_)).trans_eq ?_
    · obtain ⟨τ,u,j⟩ := rad k
      exact (H.compare u pp (half_pos H.cp) (me.inter measurableSet_Icc)
        (inter_subset_left.trans sub) j).1
    · unfold cost
      ring

theorem cellmass (an : 0 ≤ A) (me : MeasurableSet E) (sub : E ⊆ Icc 0 s)
    (cap : ∀ t ∈ E, height N Q f t ≤ A) :
    (∫ t in E, (N*f t^3)⁻¹) ≤ cost T ℓ c 3 * A ∧
    (∫ t in E, (N*f t^2)⁻¹) ≤
      2 * cost T ℓ c 2 * ((Real.sqrt N)⁻¹ / Real.sqrt Q) * Real.sqrt A ∧
    ∀ t ∈ E, (f t)⁻¹ ≤ Real.sqrt (N*Q*A) := by
  have np := H.count
  have qp := H.speed
  have c₃ := cost_pos T ℓ H.cp 3
  have c₂ := cost_pos T ℓ H.cp 2
  rcases E.eq_empty_or_nonempty with e|⟨t,b⟩
  · rw [e,setIntegral_empty,setIntegral_empty]
    exact ⟨by positivity,by positivity,fun _ u => (notMem_empty _ u).elim⟩
  have ap := (H.hpos (sub b)).trans_le (cap t b)
  let p := (Real.sqrt (N*Q*A))⁻¹
  have pp : 0 < p := by unfold p; positivity
  have e : (N*p^2*Q)⁻¹ = A := by
    unfold p
    rw [inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have cut (u : ℝ) (h : u ∈ E) : p ≤ f u := by
    have l := (cap u h).trans_eq e.symm
    have fp := H.pos u (sub h)
    unfold height at l
    have r := (inv_le_inv₀ (by positivity) (by positivity)).mp l
    exact le_of_pow_le_pow_left₀ (n:=2) (by decide) fp.le
      ((mul_le_mul_iff_right₀ np).mp ((mul_le_mul_iff_left₀ qp).mp r))
  obtain ⟨m,j⟩ := H.cutoff pp me sub cut
  rw [e] at m
  refine ⟨m,j.trans_eq ?_,fun u h => (inv_anti₀ pp (cut u h)).trans_eq (inv_inv _)⟩
  have ne := Real.sqrt_pos.mpr np
  have qe := Real.sqrt_pos.mpr qp
  have ae := Real.sqrt_pos.mpr ap
  unfold pulseTheta p
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul np.le]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt np.le, Real.sq_sqrt qp.le]

end LocalLaw

end Passages
end
end CoulombR12
