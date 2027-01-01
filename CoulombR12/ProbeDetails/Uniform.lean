import CoulombR12.ProbeDetails.Deterministic

/-! A constant independent of γ for the full proposition p:test, including the two deterministic singular integral bounds for every characteristic. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ProbeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ : ℝ} {i : Fin k} {X V Y U : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

/-- The single-trajectory conclusions are outside the probability event.
The count and the three integral bounds hold together inside it.
In particular, the probe and its prefix may depend on the sample. -/
theorem proposition_test (B : VlasovBackground) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ < 1/20 →
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ R : Fin m → ℝ,
      (∀ l, (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R l ∧ R l ≤ (n:ℝ)^(-(1/2:ℝ)+2*γ)) →
      (∀ l, Independent B K n (R l) C) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B n Ω),
        ∃ E : Set Ω, MeasurableSet E ∧ 1-Real.exp (-(n:ℝ)^γ) ≤ S.P.real E ∧
        ∀ ω ∈ E, ∀ l, ∀ s ∈ Icc 0 B.T, ∀ {k : ℕ} (P : GroupSystem k), Probe B n K (R l) s P →
          ∀ i, allWindows B (P.x i) (P.v i) (fun j t => S.Y j t ω)
            (fun j t => S.U j t ω) (R l) s C := by
  obtain ⟨D,dp,d⟩ := deterministic B K
  obtain ⟨F,_,f⟩ := Detail.uniform_closed.{u} B K
  refine ⟨max D F,dp.trans_le (le_max_left ..),?_⟩
  intro γ gp gu
  obtain ⟨N,h⟩ := f γ gp gu
  obtain ⟨N',a⟩ := probe_exists_N0_step3ScaleOK gp gu 1 zero_lt_one le_rfl
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop N',
    eventually_ge_atTop (256:ℕ)] with n hn hn' ns m hm R r
  have ok (l) := (a n hn').2.2.2 _ (r l).1 (r l).2
  refine ⟨fun l => d _ (le_max_left ..) n ns _ (ok l),?_⟩
  intro Ω _ S
  obtain ⟨E,mE,p,g⟩ := h n hn S m hm R r
  refine ⟨E,mE,p,?_⟩
  intro ω hw l s hs k P hp i
  obtain ⟨Q,q,x,v⟩ := realize hp (by omega) (ok l) hs.2 i
  rw [←x,←v]
  have t := (g ω hw l s hs.1 hs.2 Q i q).2
  exact allWindows_of_closed (probeWindowBounds_mono (Nat.cast_nonneg _)
    (ok l).1.le (probeLog_pos (by omega : 1 < n)).le (probeH_pos (by omega : 1 < n)).le
    (le_max_right ..) t)

end
end CoulombR12.ProbeDetails
