import CoulombR12.BulkDetails.Limit
import CoulombR12.Detail.BulkScale

/-! The full prefix estimate with the sharp Gronwall factor, the conditional strong-edge term and a vanishing relative coefficient. The smallness of the bootstrap bound is proved before choosing the prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BulkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}

theorem shift (B : VlasovBackground) (β γ C : ℝ)
    (bp : 0 < β) (high : γ < 1/20) (cp : 0 < C) :
    Tendsto (coefficient B C) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B n Ω)
      (ω : Ω) (s : ℝ) (P : GroupSystem n), IsPhysicalSystem B S ω s P →
      (∀ i, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
      (∀ i j, i ≠ j → (1:ℝ)/n ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
      ∀ A : ℝ, 0 < A → A ≤ 1 →
      let G := bulkStrongGraph P B.T A β
      (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) →
      ∀ b ∈ Icc 0 s,
      (∀ i U, IsBulkAdmissible G (bulkK0 β) i U →
        ∀ u ∈ Icc 0 b, ‖bulkRemainderIntegral B P i U u‖ ≤
          C*probeLog n*Real.sqrt (probeH n)*bulkRho n γ u) →
      ∀ f : Fin n → Fin n, (∀ i, f i ≠ i) →
        (∀ i j, j ≠ i → bulkWeight P B.T A i j ≤ bulkWeight P B.T A i (f i)) →
        ∀ i, ∀ t ∈ Icc 0 b,
          let W := bulkWeight P B.T A i (f i)
          let Δ := delta B β W n
          Real.exp (B.L0*B.T)*impulse P i (strong B P β A i) t ≤ Δ ∧
          ‖P.x i t-S.Y i t ω‖ ≤ coefficient B C n * bulkRho n γ t + Δ := by
  refine ⟨vanishing B C,?_⟩
  filter_upwards [eventually_ge_atTop 3,Detail.bulk_remainder_small cp high] with n ns sm
  intro Ω _ S ω s P p supp sep A ap a G card b bs rem f _ m i t ht W Δ
  have np : 1 < n := by omega
  have lp := probeLog_pos np
  have small := (mul_le_mul_of_nonneg_left
    (bulkRho_le_of_le (γ:=γ) np (bs.2.trans (p.2.1.trans B.hT_le_one)))
    (by positivity : 0 ≤ C*probeLog n*Real.sqrt (probeH n))).trans sm
  have e := exists_pairTraceBound p ns bs.1 bs.2 card cp.le
    (fun i U h t x y => rem i U h t ⟨x,y⟩) small supp sep ap
  have d : Real.exp (B.L0*B.T)*impulse P i (strong B P β A i) t ≤ Δ :=
    trace p ns a i (card i) W (m i) (fun j ne => e i j ne t ht)
  refine ⟨d,?_⟩
  have v : IsBulkAdmissible G (bulkK0 β) i (strong B P β A i) :=
    isBulkAdmissible_bulkStrongNeighbors G β bp card i
  have u := gronwall p v.1 np ⟨ht.1,ht.2.trans bs.2⟩ cp.le
    (fun u l => rem i _ v u (Icc_subset_Icc_right ht.2 l))
  rw [mul_add] at u
  exact u.trans (add_le_add (by unfold coefficient; exact le_of_eq (by ring)) d)

end
end CoulombR12.BulkDetails
