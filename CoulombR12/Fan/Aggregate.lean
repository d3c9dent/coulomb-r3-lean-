import CoulombR12.Fan.EdgeCost

/-! Uniform estimate over all the selected speed bins. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000

set_option maxHeartbeats 3000000 in
/-- Short-cell hit and large-test unions over the same scale list. -/
theorem aggregate (B : IntervalBackground) {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B.toVlasovBackground N Ω)
    (j : Fin N) (X V : ℝ → R3) {s b u D H A : ℝ}
    (hs : s ≤ B.T) (hb : 0 < b) (hb1 : b ≤ 1) (hD : 10 ≤ D) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hXm : Measurable X) (hVm : Measurable V)
    (hV : ContinuousOn V (Icc 0 s))
    (hX : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, X u - X t = ∫ v in t..u, V v)
    (hu : 0 < u) (hbu : Real.sqrt b ≤ u) (hu1 : u ≤ 1)
    (hpartition : ∀ Q ∈ Icc (Real.sqrt b) 1,
      ∃ (n : ℕ) (l r : Fin n → ℝ), (n : ℝ) ≤ A / Q ∧
        (∀ a, Icc (l a) (r a) ⊆ Icc 0 s ∧ l a ≤ r a ∧ r a - l a ≤ Q ∧
          ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a), ‖V u - V t‖ ≤ H * Q) ∧
        ∀ t ∈ Icc 0 s, ∃ a, t ∈ Icc (l a) (r a)) :
    let C := 2 * (D + H + B.Emax)
    ∃ (short large : Set PhasePoint),
      (phaseDensity (B.f 0)).real short ≤
        3 * A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * C ^ 6) * b ^ 2 * Real.sqrt b ∧
      (phaseDensity (B.f 0)).real large ≤
        3 * (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6) * b ^ 2 * u ^ 2 ∧
        ∀ z, (∃ t ∈ Icc 0 s, ‖V t - (B.Φ t z).2‖ ≤ D ∧
          min 1 (max (Real.sqrt b) ‖V t - (B.Φ t z).2‖) ≤ u ∧
          fanHitScore b (X t, V t) (B.Φ t z) < 5 * b) → z ∈ short ∪ large := by
  dsimp only
  obtain ⟨n,Q,hQ,hcover,hsumS,hsumL⟩ := capped hb hu hbu hu1
  let C := 2 * (D + H + B.Emax)
  let Ks := A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * C ^ 6)
  let Kl := B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6
  have hC : 0 < C := by dsimp [C]; linarith [B.hEmax]
  have hKs : 0 ≤ Ks := by have := B.hCf; dsimp [Ks]; positivity
  have hKl : 0 ≤ Kl := by have := B.hCf; dsimp [Kl]; positivity
  have hQpos (a) : 0 < Q a := (Real.sqrt_pos.mpr hb).trans_le (hQ a).1
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let E (a) := fanScaleHit B.toVlasovBackground X V s b (Q a) D ∩
    {z | fanEdgeTest B.toVlasovBackground X V s b (Q a) C z < ENNReal.ofReal ((b ^ 2)⁻¹)}
  let F (a) := {z | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
    fanEdgeTest B.toVlasovBackground X V s b (Q a) C z}
  refine ⟨⋃ a, E a, ⋃ a, F a, ?_, ?_, ?_⟩
  · change μ.real (⋃ a, E a) ≤ _
    have hS (a) : μ.real (E a) ≤ Ks * (b ^ 3 / Q a) := by
      obtain ⟨m, l, r, hcnt, hcell, hcov⟩ := hpartition (Q a) (hQ a)
      have ht := fan_short_cell_probability B.toVlasovBackground S j X V hb (hQpos a)
        (by linarith : 0 ≤ D) hH hs hcnt hV hX l r hcell hcov
      exact ht.trans_eq (by dsimp [Ks, C]; ring)
    calc
      _ ≤ ∑ a, μ.real (E a) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ a, Ks * (b ^ 3 / Q a) := Finset.sum_le_sum fun a _ => hS a
      _ = Ks * (∑ a, b ^ 3 / Q a) := (Finset.mul_sum ..).symm
      _ ≤ Ks * (3 * (b ^ 2 * Real.sqrt b)) := mul_le_mul_of_nonneg_left hsumS hKs
      _ = _ := by dsimp [Ks, C]; ring
  · change μ.real (⋃ a, F a) ≤ _
    have hL (a) : μ.real (F a) ≤ (Kl * b ^ 2) * Q a ^ 2 :=
      large B X V hXm hVm hs hb (hQpos a) hC
    calc
      _ ≤ ∑ a, μ.real (F a) := measureReal_iUnion_fintype_le F
      _ ≤ ∑ a, (Kl * b ^ 2) * Q a ^ 2 := Finset.sum_le_sum fun a _ => hL a
      _ = (Kl * b ^ 2) * ∑ a, Q a ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (Kl * b ^ 2) * (3 * u ^ 2) := mul_le_mul_of_nonneg_left hsumL (by positivity)
      _ = _ := by dsimp [Kl, C]; ring
  · rintro z ⟨t, ht, hv, hi, hh⟩
    let U := min 1 (max (Real.sqrt b) ‖V t - (B.Φ t z).2‖)
    have hU : U ∈ Icc (Real.sqrt b) u :=
      ⟨le_min (by simpa using Real.sqrt_le_sqrt hb1) (le_max_left ..), hi⟩
    obtain ⟨a, hlo, hhi⟩ := hcover U hU
    have hit := fan_hitScore_to_scale (z := (X t, V t)) (w := B.Φ t z)
      (b := b) (D := D) (hQpos a) (max_le hD hv) hlo hhi hh
    rcases lt_or_ge (fanEdgeTest B.toVlasovBackground X V s b (Q a) C z)
        (ENNReal.ofReal ((b ^ 2)⁻¹)) with hsmall | hlarge
    · exact Or.inl (mem_iUnion.mpr ⟨a, ⟨⟨t, ht, hit⟩, hsmall⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨a, hlarge⟩)


end
end CoulombR12.Fan
