import CoulombR12.Dependence.Bootstrap
import CoulombR12.RadialExample.Robust

/-! Uniform small perturbations through the entire time window, and the negative test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

/-- Continuous dependence and existence on the full reference interval.
The radius is fixed before choosing the C¹ tolerance. -/
theorem stable (P : Density T) (tn : 0 ≤ T) (R : ℝ) (ep : 0 < ε) :
    ∃ δ > 0, ∀ D : C11.Datum, Supported D.p R → Near (P.f 0) D.p δ →
      ∃ Q : Density T, Q.f 0 = D.p ∧ ∀ t ∈ Icc 0 T, Close P Q t ε := by
  obtain ⟨δ,dp,b⟩ := size P R ep
  have m := le_min_iff.mp b
  refine ⟨δ,dp,fun D g h => ?_⟩
  have u {S : ℝ} (Q : Density S) (sn : 0 ≤ S) (le : S ≤ T) (e : Q.f 0 = D.p) :
      Prefix P Q (envelope P R δ) S :=
    bootstrap le sn dp m.2 (by rwa [e]) (by rwa [e])
  have a : ∃ Q : Density T, Q.f 0 = D.p := by
    apply Angular.extend D T (radius P R) (ceiling P) (pos P).le
    intro S Q sn le e
    have k := u Q sn le e
    refine ⟨k.support (by rwa [e]) (right_mem_Icc.mpr sn),fun t ht => ?_⟩
    rw [Q.d_eq t ht]
    exact ciSup_le ((k.close t ht).gradient (k.inside ht) (k.small t ht))
  obtain ⟨Q,e⟩ := a
  have k := u Q tn le_rfl e
  exact ⟨Q,e,fun t ht => (k.close t ht).mono ((envelope_mono P R dp ht.2).trans m.1)⟩

theorem example_open (P : Density T) (tn : 0 ≤ T) (R : ℝ)
    (h : Isometries.Invariant (P.f 0)) (n : Directional.Negative P T) :
    ∃ δ > 0, ∀ D : C11.Datum, Supported D.p R → Near (P.f 0) D.p δ →
      ∃ Q : Density T, Q.f 0 = D.p ∧ Critical.Gap Q ∧ Directional.Negative Q T := by
  obtain ⟨ε,ep,r⟩ := RadialExample.robust P tn h n
  obtain ⟨δ,dp,d⟩ := stable P tn R ep
  refine ⟨δ,dp,fun D g i => ?_⟩
  obtain ⟨Q,e,k⟩ := d D g i
  exact ⟨Q,e,r Q (fun t ht => (k t ht).deriv)⟩

end
end CoulombR12.Dependence
