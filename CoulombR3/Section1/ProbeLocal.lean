import CoulombR3.Section1.NetClosed
import CoulombR3.Section1.ProbeIntervals
open MeasureTheory Set Filter
namespace CoulombR3.Section1
universe u
noncomputable def probeOn {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (k_star : ℕ) (C : ℝ) (m : ℕ) (R : Fin m → ℝ) : Ω → Prop :=
  fun ω =>
    ∀ (r : Fin m) (s : ℝ), 0 ≤ s → s ≤ B.T →
      ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
        k ≤ k_star → NetOn B.E B.L0 B.C0 B.Emax (R r * (Real.log (N : ℝ)) ^ 2) (N : ℝ) s TG.cls TG →
          let X : ℝ → R3 := TG.x i
          let X' : ℝ → R3 := TG.v i
          let Y : Fin N → ℝ → R3 := fun j t => S.Y j t ω
          let U : Fin N → ℝ → R3 := fun j t => S.U j t ω
          probeSingleBounds X X' Y U (R r) s C ∧
          allWindows B X X' Y U (R r) s C


theorem proposition_test_local (B : VlasovBackground) (k_star : ℕ) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 20) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω),
      ∀ (m : ℕ), m ≤ N → ∀ (R : Fin m → ℝ),
        (∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r ∧
          R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) →
        ∃ E : Set Ω, MeasurableSet E ∧
          S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
          ∀ ω ∈ E, probeOn S k_star C m R ω := by
  obtain ⟨C,hC,n,H⟩ := proposition_test_intervals.{u} B k_star γ hγ0 hγ1
  refine ⟨C,hC,n,?_⟩
  intro N hn Ω _ S m hm R hR
  obtain ⟨E,me,pr,good⟩ := H N hn S m hm R hR
  refine ⟨E,me,pr,?_⟩
  intro ω hw r s hs ht k TG i hk hi
  obtain ⟨a,b,c,d,e,f,g,q,w⟩ := hi
  exact good ω hw r s hs ht (replaceField TG B.E q) i
    ⟨hk,a,b,c,d,e,f,g,fun _ _ => rfl,w⟩
end CoulombR3.Section1


