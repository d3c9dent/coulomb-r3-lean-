import CoulombR12.Passages.Bulk
import CoulombR12.Passages.Classification

/-! Proposition p:local (a) with the individual definition of isolation.
The auxiliary reference scale is eliminated, for every requested
positive isolation tolerance. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Individual


theorem large (B : VlasovBackground)
    {β γ A₀ Tbar C₁ ε : ℝ} (params : LocalTestParams)
    (hγ : γ < 1/6) (hA : 0 < A₀) (hTbar : 0 < Tbar) (hC₁ : 0 ≤ C₁) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ} {P : GroupSystem N},
    IsPhysicalSystem B S outcome s P →
    (let G := bulkStrongGraph P B.T A₀ β
     (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
     (∀ U, IsUnionOfOneOrTwoStrongComponents G U →
       FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
     (∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
       ‖bulkRemainderIntegral B P i A t‖ ≤
         C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)) →
    NoStrictFirstThree P params B.T Tbar A₀ →
    (∀ e f : LocalEdge P, e.Adj f →
      (e.omega B.T Tbar A₀).real univ * (f.omega B.T Tbar A₀).real univ ≤
        P.N ^ (1 + params.deltaStar)) →
    (∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega B.T Tbar A₀).real univ →
      Isolated B e ε) ∧
    (∀ e : LocalEdge P, Isolated B e ε ∨ (e.dStar Tbar).real univ ≤ P.N ^ (-params.a / 2) ∨
      ((e.omega B.T Tbar A₀).real univ ≤ P.N ^ (4 * params.sigma) ∧
        e.outsideMass B.T Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ)))) ∧
    ∀ e : LocalEdge P, P.N ^ (7 / 10 : ℝ) < (e.omega B.T Tbar A₀).real univ →
      signal B e P.t₁ ≤ P.N ^ (-(3 / 10 : ℝ)) := by
  obtain ⟨δ,c,C,Cq,Θ,H,dp,_,_,cq,_,_,profile⟩ := localProfiles_of_bulk B β
  have qp := zero_lt_one.trans_le cq
  let d := min δ (ε/Cq)
  have pd : 0 < d := lt_min dp (div_pos hε qp)
  obtain ⟨k,kb⟩ := firstThree_of_bulk B (β:=β) params hγ hA hTbar hC₁ pd
  obtain ⟨l,lb⟩ := heavy B (β:=β) params hγ hA hTbar hC₁
  refine ⟨max k l,?_⟩
  intro N hn Ω _ S outcome s P hp bulk htest tree
  obtain ⟨a,b⟩ := kb ((le_max_left ..).trans hn) hp bulk htest tree
  have r (e : LocalEdge P) (he : AtScale B e d) : Isolated B e ε := by
    obtain ⟨t,ht,j⟩ := he
    have pos := P.qScale_pos_of_r_pos (P.hsep _ _ e.property.2.1 e.property.2.2 t
      (by simpa only [hp.2.2.1] using ht))
    have h : e.IsolatedAtSpeed B δ :=
      ⟨t,ht,fun _ hu => (difference hp e hu).trans
        (j.trans (mul_le_mul_of_nonneg_right (min_le_left ..) pos.le))⟩
    obtain ⟨F,q,_,_,m,_⟩ := profile hp bulk.2.1 e h
    have v := (F.hq t ht).2
    rw [m,q] at v
    exact j.trans ((mul_le_mul (min_le_right ..) v pos.le (div_pos hε qp).le).trans_eq
      (by field_simp))
  exact ⟨fun e j => r e (a e j),fun e => (b e).imp_left (r e),
    lb ((le_max_right ..).trans hn) hp bulk tree⟩

end Individual
end Passages
end
end CoulombR12

