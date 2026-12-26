import CoulombR3.Section2.BeforeTerminal
open MeasureTheory Set Filter
namespace CoulombR3.Section2
open CoulombR3.Section1
theorem proposition_local_common_list (B : ExtendedBackground)
    {m : ℕ} (params : Fin m → LocalTestParams) {β γ Cstar A₀ Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hs : 0 < Cstar) (ha : 0 < A₀) (hp : 0 < Cprobe) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ D d : Fin m → ℝ, (∀ i, 0 < D i ∧ 0 < d i) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : Fin m,
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
        IsPhysicalSystem B.toVlasovBackground S ω s P →
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
        (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω →
        bulkTreeCondition P B.T A₀ (bulkK0 β) →
        bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
        (∀ e f : LocalEdge P, e.Adj f →
          (e.omega B.T B.Tbar A₀).real univ * (f.omega B.T B.Tbar A₀).real univ ≤
            P.N ^ (1 + (params i).deltaStar)) →
        NoStrictPhysicalLocalTests P (params i) B.T B.Tbar A₀ →
        Nonempty (PhysicalLocalConclusion P B (params i) A₀ ε (D i) (d i)) := by
  obtain ⟨ε,he,H⟩ := local_common B hβ hβγ hγ hs ha hp
  choose D d h using fun i => H (params i)
  choose n hn using fun i => (h i).2.2
  exact ⟨ε,he,D,d,fun i => ⟨(h i).1,(h i).2.1⟩,Finset.univ.sup n,
    fun _ hN i => hn i ((Finset.le_sup (Finset.mem_univ i)).trans hN)⟩

theorem proposition_local_base (B : ExtendedBackground)
    (params : LocalTestParams) {β γ Cstar A₀ Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1 / 20)
    (hCstar : 0 < Cstar) (hA₀ : 0 < A₀) (hCprobe : 0 < Cprobe) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
        IsPhysicalSystem B.toVlasovBackground S ω s P →
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
        (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω →
        bulkTreeCondition P B.T A₀ (bulkK0 β) →
        bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
        (∀ e f : LocalEdge P, e.Adj f →
          (e.omega B.T B.Tbar A₀).real univ * (f.omega B.T B.Tbar A₀).real univ ≤
            P.N ^ (1 + params.deltaStar)) →
        NoStrictFirstThree P params B.T B.Tbar A₀ →
        (∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega B.T B.Tbar A₀).real univ →
          e.IsolatedAtSpeed B.toVlasovBackground ε) ∧
        (∀ e : LocalEdge P, e.IsolatedAtSpeed B.toVlasovBackground ε ∨
          (e.dStar B.Tbar).real univ ≤ P.N ^ (-params.a / 2) ∨
          ((e.omega B.T B.Tbar A₀).real univ ≤ P.N ^ (4 * params.sigma) ∧
            e.outsideMass B.T B.Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ)))) ∧
        (∀ e : LocalEdge P, P.N ^ (7/10:ℝ) < (e.omega B.T B.Tbar A₀).real univ →
          ∀ t ∈ Icc 0 P.t₁, ‖localPairCorrection B.toVlasovBackground P e.left e.right t‖ ≤ P.N ^ (-(3/10:ℝ))) := by
  intro ε hε
  obtain ⟨C₁, _, hC₁, _, Nb, hbulk⟩ :=
    proposition_bulk_proof B.toVlasovBackground β γ hβ hβγ hγ Cstar hCstar A₀ hA₀ Cprobe hCprobe
  have hγ' : γ < 1/6 := by linarith
  obtain ⟨Nl, hlocal⟩ := firstThree_of_bulk B.toVlasovBackground
    (β := β) params hγ' hA₀ B.hTbar hC₁.le hε
  obtain ⟨Nh, hheavy⟩ := localHeavyCorrection_of_bulk_eventually B.toVlasovBackground
    (β := β) params hγ' hA₀ B.hTbar hC₁.le
  let N₀ := max (max Nb Nl) Nh
  refine ⟨N₀,?_⟩
  intro N hN Ω _ S ω s P hP hstate hsep hprobe htree harm hlocaltree htest
  have hNb : Nb ≤ N := by dsimp [N₀] at hN; omega
  have hNl : Nl ≤ N := by dsimp [N₀] at hN; omega
  have hNh : Nh ≤ N := by dsimp [N₀] at hN; omega
  obtain ⟨hcomp, hgroups, hrem, _⟩ :=
    hbulk N hNb S ω s P hP hstate hsep hprobe htree harm
  have hrem' i A hA t (ht : t ∈ Icc (0 : ℝ) s) := hrem i A hA t ht.1 ht.2
  obtain ⟨hiso, hclass⟩ := hlocal hNl hP ⟨hcomp, hgroups, hrem'⟩ htest hlocaltree
  have hhard := hheavy hNh hP ⟨hcomp, hgroups, hrem'⟩ hlocaltree
  exact ⟨hiso,hclass,hhard⟩
end CoulombR3.Section2
