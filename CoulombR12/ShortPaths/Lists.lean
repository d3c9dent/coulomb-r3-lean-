import CoulombR12.ShortPaths.Expectation

/-! The displayed three inequalities for the expected number, with the finite family of admissible distinct-label lists allowed to vary. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open PathProduct

theorem expected_lists (B : IntervalBackground) (R K : ℝ) (hR : B.C0+B.Emax ≤ R)
    (k : ℕ) (hk : 1 ≤ k) (ku : k+1 ≤ 300) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (m : ℕ) (Q : Option (Fin m) → ℝ), Grid (Fan.scale n) Q ∧
    (Fintype.card (Option (Fin m)) : ℝ) ≤ countFactor * Real.log n ∧
    ∀ s X Y, Pair B s (Fan.scale n) R n K X Y k →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B.toVlasovBackground n Ω)
      (L : Finset (Fin k ↪ Fin n)),
    let b := Fan.scale n
    (∫ ω, count S L s b X Y ω ∂S.P) ≤ (n:ℝ)^k * charge B s b R C X Y Q k ∧
    (n:ℝ)^k * charge B s b R C X Y Q k ≤ combined C n b k ∧
    combined C n b k ≤ (n:ℝ)^(-(1/7:ℝ)) := by
  obtain ⟨C,cp,e⟩ := short_span B R K hR k hk ku
  refine ⟨C,cp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually e] with n hn
  obtain ⟨m,Q,g,r,a⟩ := hn
  refine ⟨m,Q,g,r,?_⟩
  intro s X Y h Ω inst S L b
  have t := a s X Y h
  rw [expectation S L h.time h.left h.right]
  exact ⟨(mul_le_mul_of_nonneg_right (lists L) measureReal_nonneg).trans t.1,t.2⟩

end
end CoulombR12.ShortPaths
