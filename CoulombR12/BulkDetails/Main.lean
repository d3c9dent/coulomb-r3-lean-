import CoulombR12.Detail.Uniform
import CoulombR12.NetDetails.Union
import CoulombR3.Section1.BulkInitialSeparation

/-! Full p:bulk. The true bound precedes Cstar. The remainder constant precedes γ and A₀. The probability of an initial separation failure is accounted for separately. -/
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

theorem proposition_bulk (B : VlasovBackground) (β : ℝ) (bp : 0 < β) :
    ∃ Cprobe C Csep : ℝ, 0 < Cprobe ∧ 0 < C ∧ 0 < Csep ∧
    ∀ Cstar : ℝ, 0 < Cstar → ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ γ : ℝ, β < γ → γ < 1/20 →
    ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω),
      S.P.real {ω | ∃ i j : Fin N, i ≠ j ∧
        ‖(S.Z i ω).1 - (S.Z j ω).1‖ < (1:ℝ)/N} ≤ Csep/N ∧
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-(N:ℝ)^γ) ≤ S.P.real E ∧
        ∀ ω ∈ E, probeAll S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω ∧
        (∀ i, B.f 0 (S.Z i ω) ≠ 0) ∧
        ((∀ i j, i ≠ j → (1:ℝ)/N ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
          ∀ A₀ : ℝ, 0 < A₀ → A₀ ≤ 1 → ∀ s : ℝ, ∀ P : GroupSystem N,
          IsPhysicalSystem B S ω s P →
          bulkTreeCondition P B.T A₀ (bulkK0 β) →
          bulkArmCondition P B.T A₀ ⌊probeLog N⌋₊ Cstar →
          let G := bulkStrongGraph P B.T A₀ β
          (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
          (∀ U, IsUnionOfOneOrTwoStrongComponents G U →
            FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
          (∀ i, ∀ A : Finset (Fin N), i ∉ A → (∀ j, G.Adj i j → j ∈ A) →
            A.card < 2 * bulkK0 β → ∀ t ∈ Icc 0 s,
              ‖∫ u in (0:ℝ)..t, (∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i),
                bulkPairForce P i j u) - B.E u (P.x i u)‖ ≤
                C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t) ∧
          ∀ i, BoundedVariationOn (P.v i) (Icc 0 s) ∧
            bulkSupOn (fun t => ‖P.x i t‖ + ‖P.v i t‖) s +
            (eVariationOn (P.v i) (Icc 0 s)).toReal +
            (∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc 0 s)) +
            bulkMaxPairInverseSep P i s ≤ C) := by
  obtain ⟨A,C,ap,cp,test,bulk⟩ := Detail.uniform_bulk.{u} B β bp
  obtain ⟨D,dp,l,sep⟩ := proposition_bulk_initial_separation.{u} B
  refine ⟨A,C,D,ap,cp,dp,?_⟩
  intro L lp
  obtain ⟨F,fp,v⟩ := bulk L lp
  refine ⟨F,fp,?_⟩
  intro γ low high
  obtain ⟨k,f⟩ := test γ low high
  obtain ⟨m,g⟩ := v γ low high
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop l,eventually_ge_atTop m] with N nk nl nm
  intro Ω _ S
  obtain ⟨E,me,w,h⟩ := f N nk S
  obtain ⟨u,z⟩ := NetDetails.support S
  have eq : E \ NetDetails.outside S =ᵐ[S.P] E := by
    have h₀ : ∀ᵐ x ∂S.P, x ∉ NetDetails.outside S := ae_iff.mpr (by simpa using z)
    filter_upwards [h₀] with x hx
    simp [hx]
  refine ⟨sep N nl S,E \ NetDetails.outside S,me.diff u,
    w.trans_eq (measureReal_congr eq.symm),?_⟩
  intro ω hw
  have good := h ω hw.1
  have supp : ∀ i, B.f 0 (S.Z i ω) ≠ 0 := fun i e => hw.2 ⟨i,e⟩
  refine ⟨?_,supp,?_⟩
  · intro r s st en k TG i hi
    obtain ⟨one,win⟩ := good r s st en TG i hi
    exact ⟨one,allWindows_of_closed win⟩
  intro space A₀ a b s P p tree arms
  obtain ⟨c,e,d,m⟩ := g N nm A₀ a b S ω s P p
    (fun i => B.hf_support 0 ⟨le_rfl,B.hT.le⟩ _ (supp i)) space good tree arms
  exact ⟨c,e,fun i A hi ne small t ht => d i A ⟨hi,ne,small⟩ t ht.1 ht.2,m⟩

end
end CoulombR12.BulkDetails
