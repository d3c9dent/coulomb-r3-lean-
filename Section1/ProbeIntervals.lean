import CoulombR3.Section1.ProbeProof
open MeasureTheory Set Filter
namespace CoulombR3.Section1
universe u
noncomputable def allWindows (B : VlasovBackground) {N : ℕ}
    (X X' : ℝ → R3) (Y U : Fin N → ℝ → R3) (R s C : ℝ) : Prop :=
  ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s → b-a ≤ probeH N →
    ∀ J' : Set ℝ, Ioo a b ⊆ J' → J' ⊆ Icc a b →
    ((probeHits X X' Y U R J').card : ℝ) ≤ C * (N : ℝ) * R ^ 2 * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (Y j) (U j) R J' 2) ≤
      C * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (Y j) (U j) R J' 3) ≤
      C * probeLog N * probeH N ∧
    ‖(N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral X X' (Y j) (U j) R J')
        - ∫ t in J', B.E t (X t)‖ ≤ C * R * probeLog N * probeH N


theorem allWindows_of_closed {B : VlasovBackground} {N : ℕ}
    {X V : ℝ → R3} {Y U : Fin N → ℝ → R3} {R s C : ℝ}
    (h : probeWindowBounds B X V Y U R s C) : allWindows B X V Y U R s C := by
  intro a b ha hab hb hlen J hlo hhi
  obtain ⟨cnt,h2,h3,hf⟩ := h (Icc a b) ⟨a,b,ha,hab,hb,hlen,rfl⟩
  have sub : probeHits X V Y U R J ⊆ probeHits X V Y U R (Icc a b) := by
    intro i hi
    simp only [probeHits,Finset.mem_filter] at hi ⊢
    obtain ⟨hu,t,ht,hit⟩ := hi
    exact ⟨hu,t,hhi ht,hit⟩
  have eq : J =ᵐ[volume] Icc a b := by
    filter_upwards [show Ioo a b =ᵐ[volume] Icc a b from Ioo_ae_eq_Icc] with t ht
    exact ⟨fun h => hhi h,fun h => hlo (ht.mpr h)⟩
  have cut (D : Set ℝ) : volume.restrict (J ∩ D) = volume.restrict (Icc a b ∩ D) :=
    Measure.restrict_congr_set (eq.inter (Eventually.of_forall fun _ => Iff.rfl))
  refine ⟨le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) cnt,?_⟩
  simp only [probeSingularIntegral,probeRawIntegral,probeFieldIntegral,cut,Measure.restrict_congr_set eq]
  exact ⟨h2,h3,hf⟩
noncomputable def probeAll {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (k_star : ℕ) (C : ℝ) (m : ℕ) (R : Fin m → ℝ) : Ω → Prop :=
  fun ω =>
    ∀ (r : Fin m) (s : ℝ), 0 ≤ s → s ≤ B.T →
      ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
        IsProbeMember B N k_star (R r) s TG i →
          let X : ℝ → R3 := TG.x i
          let X' : ℝ → R3 := TG.v i
          let Y : Fin N → ℝ → R3 := fun j t => S.Y j t ω
          let U : Fin N → ℝ → R3 := fun j t => S.U j t ω
          probeSingleBounds X X' Y U (R r) s C ∧
          allWindows B X X' Y U (R r) s C


theorem proposition_test_intervals (B : VlasovBackground) (k_star : ℕ) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 20) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω),
      ∀ (m : ℕ), m ≤ N → ∀ (R : Fin m → ℝ),
        (∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r ∧
          R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) →
        ∃ E : Set Ω, MeasurableSet E ∧
          S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
          ∀ ω ∈ E, probeAll S k_star C m R ω := by
  obtain ⟨C,hC,n,H⟩ := proposition_1_3.{u} B k_star γ hγ0 hγ1
  refine ⟨C,hC,n,?_⟩
  intro N hn Ω _ S m hm R hR
  obtain ⟨E,me,pr,good⟩ := H N hn S m hm R hR
  refine ⟨E,me,pr,?_⟩
  intro ω hw r s hs ht k TG i hi
  obtain ⟨one,win⟩ := good ω hw r s hs ht TG i hi
  exact ⟨one,allWindows_of_closed win⟩
end CoulombR3.Section1

