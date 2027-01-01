import CoulombR3.Section2.PrefixMass
import CoulombR12.Passages.Profile

/-! Continuity in the centre of the window and attainment of the physical outside mass for the full prefix, including a zero-length prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DensityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

open CoulombR3.Section2.PrefixMass

/-- The record uses exactly the scale conventions in the local criteria. -/
theorem parameters (p : LocalTestParams) :
    0 < p.lam ∧ p.lam < 10^(-8:ℤ) ∧ 100*p.lam ≤ p.lamStar ∧
    p.lamStar < 10^(-5:ℤ) ∧ p.rhoStar = p.lamStar/100 ∧ p.sigma = p.lam/100 ∧
    p.rho = p.sigma/100 ∧ p.a = p.rho/100 ∧ 0 < p.deltaStar ∧ p.deltaStar < p.a/100 ∧
    0 < p.nu ∧ p.nu < p.a/100 ∧ p.chi = p.nu/1000 := by
  refine ⟨p.hlam_pos,p.hlam_lt,p.hlamStar_lo,p.hlamStar_lt,rfl,rfl,rfl,rfl,p.hdelta_pos,
    ?_,p.hnu_pos,?_,rfl⟩
  · rw [p.a_eq]; exact p.hdelta_lt
  · rw [p.a_eq]; exact p.hnu_lt

theorem attained (e : LocalEdge P) (h0 : P.t₀ = 0) (hn : 3 ≤ P.N)
    (tp : 0 < T) (bp : 0 < Tbar) (A : ℝ) :
    Continuous (fun z => (e.omega T Tbar A).real {t | P.N^(-(3/100:ℝ)) < |t-z|}) ∧
    ∃ z ∈ Icc (-Tbar) T, e.outsideMass T Tbar A =
      (e.omega T Tbar A).real {t | P.N^(-(3/100:ℝ)) < |t-z|} := by
  let μ := e.omega T Tbar A
  let : IsFiniteMeasure μ := ⟨(e.omega_finite h0 tp hn).lt_top⟩
  let : NullSingletonClass μ := omega_null e T Tbar A
  have dp := Real.rpow_nonneg P.hN.le (-(3/100:ℝ))
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have eq (z : ℝ) : PrefixMass.mass μ (tailSet (P.N^(-(3/100:ℝ))) z) P.t₁ =
      μ.real {t | P.N^(-(3/100:ℝ)) < |t-z|} := Wend e T Tbar A hs _
  constructor
  · exact ((tails μ dp).comp (continuous_const.prodMk continuous_id :
      Continuous (fun z : ℝ => (P.t₁,z)))).congr eq
  obtain ⟨z,hz,he⟩ := PrefixMass.attained μ dp (show -Tbar ≤ T by linarith) P.t₁
  exact ⟨z,hz,(Rend e T Tbar A hs).symm.trans (he.trans (eq z))⟩

end
end CoulombR12.DensityDetails
