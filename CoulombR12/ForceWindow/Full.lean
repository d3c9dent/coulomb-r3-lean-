import CoulombR12.ForceWindow.General

/-! The bulk proposition together with the unsigned per-particle comparison, the local impulse and the signed increment, on one event. -/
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

theorem proposition_bulk_windows (B : VlasovBackground) (β : ℝ) (bp : 0 < β) :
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
          (∀ i, BoundedVariationOn (P.v i) (Icc 0 s) ∧
            bulkSupOn (fun t => ‖P.x i t‖ + ‖P.v i t‖) s +
            (eVariationOn (P.v i) (Icc 0 s)).toReal +
            (∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc 0 s)) +
            bulkMaxPairInverseSep P i s ≤ C) ∧
          (∀ b ∈ Icc 0 s, ∃ r : Fin (dyadicScaleCount N γ),
            bulkRho N γ b ≤ dyadicScaleList N γ r ∧ dyadicScaleList N γ r ≤ 2*bulkRho N γ b) ∧
          ∀ i U, IsBulkAdmissible G (bulkK0 β) i U →
          ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b-a ≤ probeH N →
          ∀ r : Fin (dyadicScaleCount N γ),
            let R := dyadicScaleList N γ r
            bulkRho N γ b ≤ R → R ≤ 2*bulkRho N γ b →
            ∀ J : Set ℝ, Ioo a b ⊆ J → J ⊆ Icc a b →
            (∑ j, ∫ t in J, ‖actual P i U j t - star P S ω i R j t‖) ≤
              ForceScale.constant B β Cstar Cprobe * R * probeLog N * Real.sqrt (probeH N) ∧
            (∑ j, ∫ t in J, ‖actual P i U j t‖) ≤
              Cprobe * probeH N + ForceScale.constant B β Cstar Cprobe * R * probeLog N * Real.sqrt (probeH N) ∧
            (∑ j, ∫ t in J, ‖actual P i U j t‖) ≤ (Cprobe+1)*probeH N ∧
            ‖bulkRemainderIntegral B P i U b - bulkRemainderIntegral B P i U a‖ ≤
              step B β Cstar Cprobe * (probeLog N * Real.sqrt (probeH N)) *
                ((N:ℝ)^(-(1/2:ℝ)+γ)) * Real.exp (b/probeH N)) := by
  obtain ⟨D,C,H,dp,cp,hp,v⟩ := BulkDetails.proposition_bulk.{u} B β bp
  refine ⟨D,C,H,dp,cp,hp,?_⟩
  intro L lp
  obtain ⟨_,_,g⟩ := v L lp
  refine ⟨allowance B β L D,allowance_pos B β L dp,?_⟩
  intro γ low high
  filter_upwards [g γ low high,closed.{u} B β γ L D bp low high lp.le dp]
    with N ev cl
  intro Ω _ S
  obtain ⟨sep,E,m,pr,h⟩ := ev S
  refine ⟨sep,E,m,pr,?_⟩
  intro ω hw
  obtain ⟨all,supp,q⟩ := h ω hw
  refine ⟨all,supp,?_⟩
  intro space A ap a s P p tree arm G
  obtain ⟨card,group,_,tv⟩ := q space A ap a s P p tree arm
  obtain ⟨rem,sc,win⟩ := cl S ω s P p
    (fun i => B.hf_support 0 ⟨le_rfl,B.hT.le⟩ _ (supp i)) space (closed_probes all) A ap a tree arm
  refine ⟨card,group,fun i U hi ne size => rem i U ⟨hi,ne,size⟩,tv,sc,?_⟩
  intro i U adm x b ha ab bs len r R l u J i₀ i₁
  exact all_intervals (win i U adm x b ha ab bs len r l u) i₀ i₁

end
end CoulombR12.ForceWindow
