import CoulombR12.ForceWindow.Read

/-! The comparison holds for every rounded scale and every admissible prefix, uniformly over C₁ once the particle threshold is chosen. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceWindow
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
open ForceSecant
open ForceScale
variable {F σ : ℝ}

theorem all_prefixes (B : VlasovBackground) (β γ C D F : ℝ)
    (bp : 0 < β) (bg : β < γ) (gp : γ < 1/20) (cp : 0 ≤ C) (dp : 0 < D) (fp : 0 < F) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B n Ω)
      (ω : Ω) (s : ℝ) (P : GroupSystem n), IsPhysicalSystem B S ω s P →
      (∀ i, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
      (∀ i j, i ≠ j → (1:ℝ)/n ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
      probeGood S (bulkKStar β) D (dyadicScaleCount n γ) (dyadicScaleList n γ) ω →
      ∀ A : ℝ, 0 < A → A ≤ 1 →
      bulkTreeCondition P B.T A (bulkK0 β) →
      bulkArmCondition P B.T A ⌊probeLog n⌋₊ C →
      let G := bulkStrongGraph P B.T A β
      ∀ σ ∈ Icc 0 s,
      (∀ i U, IsBulkAdmissible G (bulkK0 β) i U →
        ∀ t ∈ Icc 0 σ, ‖bulkRemainderIntegral B P i U t‖ ≤
          F*probeLog n*Real.sqrt (probeH n)*bulkRho n γ t) →
      ∀ i U, IsBulkAdmissible G (bulkK0 β) i U →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ σ → b-a ≤ probeH n →
      ∀ r : Fin (dyadicScaleCount n γ),
        let R := dyadicScaleList n γ r
        bulkRho n γ b ≤ R → R ≤ 2*bulkRho n γ b →
        Claims B P S ω β γ C D i U a b R := by
  filter_upwards [prepare B bp bg gp cp dp fp, (BulkDetails.shift.{u} B β γ F bp gp fp).2]
    with n z shift
  intro Ω _ S ω s P p supp sep good A ap a1 tree arm G σ hs rem i U adm a b ha ab hb len r R rho top
  have np := z.size
  have one : 1 < n := by omega
  have pn := p.2.2.2.2.1
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp := probeLog_pos one
  have hp := probeH_pos one
  have bs := hb.trans hs.2
  have nb := ha.trans ab
  have card : ∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β :=
    bulkStrongComponent_card_le P B.T A β (by rw [pn];exact_mod_cast one) bp tree
  have small := (mul_le_mul_of_nonneg_left (bulkRho_le_of_le (γ:=γ) one
    (bs.trans (p.2.1.trans B.hT_le_one))) (by positivity : 0 ≤ F*probeLog n*Real.sqrt (probeH n))).trans z.small
  have rsmall : F*probeLog n*Real.sqrt (probeH n)*bulkRho n γ b ≤ R*probeLog n^2 := by
    calc
      _ = F*Real.sqrt (probeH n)*probeLog n*bulkRho n γ b := by ring
      _ ≤ probeLog n*probeLog n*R := mul_le_mul
        (mul_le_mul_of_nonneg_right z.probe lp.le) rho (bulkRho_nonneg (by omega)) (by positivity)
      _ = _ := by ring
  have m : ∀ i U, IsBulkAdmissible G (bulkK0 β) i U → ∀ t, 0 ≤ t → t ≤ b →
      ‖bulkRemainderIntegral B P i U t‖ ≤ F*probeLog n*Real.sqrt (probeH n)*bulkRho n γ t :=
    fun i U h t x y => rem i U h t ⟨x,y.trans hb⟩
  obtain ⟨single,win⟩ := exists_probeBounds_physical p np nb bs card fp.le m small r rsmall supp sep good i
  have tr := exists_pairTraceBound p np nb bs card fp.le m small supp sep ap
  have inv := exists_pairTraceInvBound p np nb bs card fp.le m small supp sep ap
  obtain ⟨f,ne,mx⟩ := exists_offDiag_maximizer (show 2 ≤ n by omega) (bulkWeight P B.T A)
  have sh := shift S ω s P p supp sep A ap a1 card σ hs rem f ne mx
  obtain ⟨low,hi⟩ := dyadicScale_mem_scaleRange one (bp.trans bg).le r
  have rp := (Real.rpow_pos_of_pos nn _).trans_le low
  refine read p z dp ha ab bs len rp hi top win (comparison p z bp cp dp ap a1 arm tree
    ne mx adm ha ab bs len low win single (fun j e => tr i j e b ⟨nb,le_rfl⟩) fp ?_
    (fun j e t h => inv i j e t ⟨ha.trans h.1,h.2⟩))
  intro j t h
  exact (sh j t ⟨ha.trans h.1,h.2.trans hb⟩).2.trans (add_le_add
    (mul_le_mul_of_nonneg_left ((bulkRho_le_of_le one h.2).trans rho)
      (by unfold coefficient; positivity)) le_rfl)

end
end CoulombR12.ForceWindow
