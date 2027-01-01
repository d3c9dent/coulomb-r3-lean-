import CoulombR12.Detail.Probes
import CoulombR12.Detail.Bulk
import CoulombR3.Section3.StopInput

/-! Uniform constants shared by the tests and the physical comparison in R12. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Detail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

/-- Dyadic probe events and the estimates on their physical prefixes.
Cprobe and C are independent of all four later parameters. -/
theorem uniform_bulk (B : VlasovBackground) (β : ℝ) (hβ : 0 < β) :
    ∃ Cprobe C : ℝ, 0 < Cprobe ∧ 0 < C ∧
    (∀ γ : ℝ, β < γ → γ < 1/20 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω),
        ∃ E : Set Ω, MeasurableSet E ∧ S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
          ∀ ω ∈ E, probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ)
            (dyadicScaleList N γ) ω) ∧
    ∀ Cstar : ℝ, 0 < Cstar → ∃ R : ℝ, 0 < R ∧
    ∀ γ : ℝ, β < γ → γ < 1/20 → ∃ N₀ : ℕ,
      ∀ (N : ℕ), N₀ ≤ N → ∀ A₀ : ℝ, 0 < A₀ → A₀ ≤ 1 →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
          (ω : Ω) (s : ℝ) (P : GroupSystem N),
          IsPhysicalSystem B S ω s P →
          (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
          (∀ i j : Fin N, i ≠ j →
            (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
          probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ)
            (dyadicScaleList N γ) ω →
          bulkTreeCondition P B.T A₀ (bulkK0 β) →
          bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
          let G := bulkStrongGraph P B.T A₀ β
          (∀ i : Fin N, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
            (∀ U : Finset (Fin N),
              IsUnionOfOneOrTwoStrongComponents G U →
                FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
            (∀ (i : Fin N) (A : Finset (Fin N)),
              IsBulkAdmissible G (bulkK0 β) i A →
                ∀ t : ℝ, 0 ≤ t → t ≤ s →
                  ‖bulkRemainderIntegral B P i A t‖ ≤
                    R * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t) ∧
            (∀ i : Fin N, bulkTrueBounds P s i C) := by
  obtain ⟨Cprobe,hCp,test⟩ := uniform_closed.{u} B (bulkKStar β)
  obtain ⟨C,hC,bulk⟩ := proposition_bulk.{u} B β hβ Cprobe hCp
  refine ⟨Cprobe,C,hCp,hC,?_,bulk⟩
  intro γ low high
  obtain ⟨n,test⟩ := test γ (hβ.trans low) high
  refine ⟨max 2 n,?_⟩
  intro N hN Ω _ S
  have hn : 1 < N := (le_max_left ..).trans hN
  exact test N ((le_max_right ..).trans hN) S _
    (CoulombR3.Section3.Stop.dyadic_count hn (hβ.trans low) high) _
    (dyadicScale_mem_scaleRange hn (hβ.trans low).le)

end
end CoulombR12.Detail
