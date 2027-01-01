import CoulombR12.PinForceDetails.Radial

/-! The coefficient of the velocity variational equation on the whole positive half-line, with the exact factor one half. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N C Q M p q r h R K δ α ψ ε ι τ L : ℝ} {n : ℕ}

theorem derivative_integral (pp : 0 < p) (qp : 0 < Q) :
    IntegrableOn (fun s : ℝ => s/(p+Q*s)^3) (Ioi 0) ∧
    (∫ s : ℝ in Ioi 0, s/(p+Q*s)^3) = 1/(2*p*Q^2) := by
  let g := fun s : ℝ => (1-p/(p+Q*s))^2/(2*p*Q^2)
  have df : ∀ s ∈ Ici 0, HasDerivAt g (s/(p+Q*s)^3) s := by
    intro s hs
    have d : 0 < p+Q*s := add_pos_of_pos_of_nonneg pp (mul_nonneg qp.le hs)
    have m := ((hasDerivAt_const s p).div
      (((hasDerivAt_id' s).const_mul Q).const_add p) d.ne').const_sub 1
    refine ((m.pow 2).div_const (2*p*Q^2)).congr_deriv ?_
    norm_num
    field_simp
    ring
  have v : Tendsto (fun s : ℝ => p+Q*s) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left pp.le) (tendsto_id.const_mul_atTop qp)
  have t : Tendsto g atTop (𝓝 (1/(2*p*Q^2))) := by
    simpa only [g,sub_zero,one_pow] using (((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=p)).div_atTop v)).pow 2).div_const (2*p*Q^2)
  have z : ∀ s ∈ Ioi (0:ℝ), 0 ≤ s/(p+Q*s)^3 := by
    intro s hs
    have := mem_Ioi.mp hs
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' df z t,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' df z t]
  simp [g,pp.ne']

theorem coefficient (pp : 0 < p) (qp : 0 < Q) :
    C/N * (∫ s : ℝ in Ioi 0, s/(p+Q*s)^3) = C/2 * (N*p*Q^2)⁻¹ := by
  rw [(derivative_integral pp qp).2]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end
end CoulombR12.SpanDetails
