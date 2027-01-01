import CoulombR12.ForceWindow.Prefix

/-! The L¹ comparison drives the continuity bootstrap itself. After closure, no initial prefix estimate is assumed. -/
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

def allowance (B : VlasovBackground) (β C D : ℝ) :=
  2 * (step B β C D / (1-Real.exp (-1)))

theorem allowance_pos (B : VlasovBackground) (β C : ℝ) (dp : 0 < D) :
    0 < allowance B β C D :=
  mul_pos (by norm_num) (div_pos (step_pos B β C dp)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))))

theorem closed (B : VlasovBackground) (β γ C D : ℝ)
    (bp : 0 < β) (bg : β < γ) (gp : γ < 1/20) (cp : 0 ≤ C) (dp : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B n Ω)
      (ω : Ω) (s : ℝ) (P : GroupSystem n), IsPhysicalSystem B S ω s P →
      (∀ i, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
      (∀ i j, i ≠ j → (1:ℝ)/n ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
      probeGood S (bulkKStar β) D (dyadicScaleCount n γ) (dyadicScaleList n γ) ω →
      ∀ A : ℝ, 0 < A → A ≤ 1 →
      bulkTreeCondition P B.T A (bulkK0 β) →
      bulkArmCondition P B.T A ⌊probeLog n⌋₊ C →
      let G := bulkStrongGraph P B.T A β
      (∀ i U, IsBulkAdmissible G (bulkK0 β) i U →
        ∀ t ∈ Icc 0 s, ‖bulkRemainderIntegral B P i U t‖ ≤
          allowance B β C D*probeLog n*Real.sqrt (probeH n)*bulkRho n γ t) ∧
      (∀ b ∈ Icc 0 s, ∃ r : Fin (dyadicScaleCount n γ),
        bulkRho n γ b ≤ dyadicScaleList n γ r ∧ dyadicScaleList n γ r ≤ 2*bulkRho n γ b) ∧
      ∀ i U, IsBulkAdmissible G (bulkK0 β) i U →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b-a ≤ probeH n →
      ∀ r : Fin (dyadicScaleCount n γ),
        let R := dyadicScaleList n γ r
        bulkRho n γ b ≤ R → R ≤ 2*bulkRho n γ b →
        Claims B P S ω β γ C D i U a b R := by
  have fp := allowance_pos B β C dp
  filter_upwards [large,rounding (bp.trans bg),
    all_prefixes.{u} B β γ C D _ bp bg gp cp dp fp] with n ⟨np,_⟩ scale one
  intro Ω _ S ω s P p supp sep good A ap a1 tree arm G
  have r (b : ℝ) (h : b ∈ Icc 0 s) := exists_dyadicScale_between np
    (bp.trans bg) h.1 (h.2.trans (p.2.1.trans B.hT_le_one)) scale
  have windows := one S ω s P p supp sep good A ap a1 tree arm
  have rem : ∀ i U, IsBulkAdmissible G (bulkK0 β) i U →
      ∀ t ∈ Icc 0 s, ‖bulkRemainderIntegral B P i U t‖ ≤
        allowance B β C D*probeLog n*Real.sqrt (probeH n)*bulkRho n γ t := by
    intro i U adm t ht
    refine bulk_continuity_bootstrap p (β:=β) (γ:=γ) (A₀:=A)
      (by omega) (step_pos B β C dp) ?_ i U adm t ht.1 ht.2
    intro x lx hx m j V c a b ha ab bx l
    obtain ⟨k,k₁,k₂⟩ := r b ⟨ha.trans ab,bx.trans hx⟩
    exact (windows x ⟨lx,hx⟩ (fun j V c u h => m j V c u h.1 h.2)
      j V c a b ha ab bx l k k₁ k₂).2.2.2
  exact ⟨rem,r,windows s ⟨p.1,le_rfl⟩ rem⟩

end
end CoulombR12.ForceWindow
