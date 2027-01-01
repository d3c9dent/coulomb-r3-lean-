import CoulombR12.NetDetails.Union

/-! The scale list is fixed before the draw. One event covers support, all prefixes and every closed grid interval of length at most 2h, including singletons. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.NetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

open ConcentrationDetails

theorem simultaneous (B : VlasovBackground) (K : ℕ) :
    ∃ C D c : ℝ, 0 < C ∧ 0 < D ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < 1/20 →
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ R : Fin m → ℝ,
      (∀ r, (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R r ∧ R r ≤ (n:ℝ)^(-(1/2:ℝ)+2*γ)) →
      ∃ T : Tables B K n R C D, ∀ {Ω : Type u} [MeasurableSpace Ω]
        (S : CharacteristicSample B n Ω) (j : Fin n),
        MeasurableSet (failures T S j) ∧
        S.P.real (failures T S j) ≤ Real.exp ((D+1)*(probeLog n)^2 -
          c * (n:ℝ)^(2*γ) * probeH n / probeLog n) ∧
        Real.exp ((D+1)*(probeLog n)^2 -
          c * (n:ℝ)^(2*γ) * probeH n / probeLog n) ≤ Real.exp (-(n:ℝ)^γ) := by
  obtain ⟨C,D,hc,hd,e⟩ := representatives B K
  obtain ⟨c,cp,v⟩ := concentration.{u} B K
  refine ⟨C,D,c,hc,hd,cp,?_⟩
  intro γ gp g
  obtain ⟨N,f⟩ := probe_exists_N0_step3ScaleOK gp g 1 zero_lt_one le_rfl
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 256,e γ gp g,tail hd cp gp g]
    with n nn ns h u
  intro m mn R ok
  let T : Tables B K n R C D := fun p =>
    Classical.choice (h (R p.1) (ok p.1).1 (ok p.1).2 (endPoint p) (times p))
  refine ⟨T,?_⟩
  intro Ω _ S j
  have rp (r) := (f n nn).2.2.2 (R r) (ok r).1 (ok r).2
  have a (p : Entry T) : MeasurableSet (rejects T S j p) ∧
      S.P.real (rejects T S j p) ≤ 12*Real.exp (-speed c γ n) := by
    let z := (T p.1).row p.2.1
    unfold rejects
    dsimp only
    split
    · next l =>
      have q := v ns S (rp p.1.1) _ (times p.1) z.group z.valid z.index _ _
        l.1 l.2.1 l.2.2.1 l.2.2.2 j
      exact ⟨q.1,q.2.trans (slow (by omega) cp (ok _).1)⟩
    rw [measureReal_empty]
    exact ⟨MeasurableSet.empty,by positivity⟩
  obtain ⟨l,b⟩ := combine T S j (by positivity : 0 ≤ 12*Real.exp (-speed c γ n)) mn a
  exact ⟨l,b.trans u.1,u.2⟩

end
end CoulombR12.NetDetails
