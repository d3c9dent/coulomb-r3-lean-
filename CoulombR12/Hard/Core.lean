import CoulombR12.Hard.Pin

/-! The comparison with Kepler on the inner interval. Both half-moment
bounds are computed on subintervals of that interval itself. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Profile
variable {k : ℕ} {S : GroupSystem k} {i j : Fin k} (F : Profile S i j)


theorem hardpredict_core_of_pin
    (P : IsolatedPair) (Z : KeplerSolution)
    (hs : P.s = S.t₁) (hN : P.N = S.N) (hNZ : Z.N = P.N)
    (hrEq : ∀ t ∈ Icc 0 P.s, P.r t = S.r i j t)
    {l a b C₇ H G₀ : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hl : 0 ≤ l) (hb : b ≤ P.s)
    (hbZ : b ≤ Z.T) (hlen : b - l ≤ 1)
    (hH : 0 ≤ H) (hshort : H ≤ F.lag) (hleft : a - l ≤ H) (hright : b - a ≤ H)
    (hG₀ : 0 ≤ G₀) (hg : ∀ t ∈ Icc 0 P.s, ‖P.g t‖ ≤ G₀)
    (hpin : S.r i j a ≤ C₇ * F.p) (hya : P.y a = Z.z a) (hva : P.v a = Z.v a) :
    let B := 1 + C₇ / F.c
    let c := F.c / B
    let C := F.C * B
    let M := 24 * (c ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
    let E := 2 * G₀ + P.D₀ * C * (F.p + F.Q * H) * H
    (1 + M * Real.exp M) * E < c * F.Q / 2 →
    (∀ t ∈ Icc l b, ‖P.y t - Z.z t‖ < P.r t / 2) ∧
    (∀ t ∈ Icc l b, ‖P.v t - Z.v t‖ ≤ (1 + M * Real.exp M) * E) ∧
    (∫ t in l..b, ‖(2 / P.N) • (coulombK (P.y t) - coulombK (Z.z t))‖ ≤
      2 * (M * Real.exp M * E)) := by
  dsimp only
  let B := 1 + C₇ / F.c
  let c := F.c / B
  let C := F.C * B
  let M := 24 * (c ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
  let E := 2 * G₀ + P.D₀ * C * (F.p + F.Q * H) * H
  intro hsmall
  have hsub : Icc l b ⊆ Icc 0 P.s := Icc_subset_Icc hl hb
  have ha := hsub (show a ∈ Icc l b from ⟨hla, hab⟩)
  have ha' : a ∈ Icc 0 S.t₁ := hs ▸ ha
  have hc₀ := F.hc
  have hC₀ := F.hC
  have hp := F.p_pos
  have hQ := F.hQ
  have hN' := P.hN
  have hD := P.hD₀
  have hC₇ : 0 ≤ C₇ :=
    nonneg_of_mul_nonneg_left ((F.hsep a ha').le.trans hpin) hp
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hM : 0 ≤ M := by unfold M pulseTheta; positivity [S.hN]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hrad (t : ℝ) (ht : t ∈ Icc l b) :
      c * (F.p + F.Q * |t - a|) ≤ P.r t ∧ P.r t ≤ C * (F.p + F.Q * |t - a|) := by
    rw [hrEq t (hsub ht)]
    exact F.radial_profile_at_pin ha' hpin t (hs ▸ hsub ht) (le_trans
      (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩) hshort)
  have law : Trace P.N F.Q P.r P.s :=
    ⟨P.hN,F.hQ,P.hs,P.r_cont,fun _ hz => P.r_pos hz⟩
  have hfull (u v : ℝ) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      (∫ t in u..v, |t - a| * (24 / (P.N * P.r t ^ 3))) ≤ M := by
    have h := Icc_subset_Icc hu hv
    have hbound := (law.compare ha hp hc measurableSet_Icc (h.trans hsub)
      (fun t ht => (hrad t (h ht)).1)).2.1
    rw [intervalIntegral.integral_of_le huv,← integral_Icc_eq_integral_Ioc]
    have heq (t : ℝ) : |t - a| * (24 / (P.N * P.r t ^ 3)) =
        24 * (|t - a| / (P.N * P.r t ^ 3)) := by ring
    simp_rw [heq]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 24)).trans_eq
      (by rw [hN]; unfold M; ring)
  have hpert (t : ℝ) (ht : t ∈ Icc l b) : ‖P.g t - P.g a + ∫ u in a..t, P.E u‖ ≤ E := by
    have hd (u : ℝ) (hu : u ∈ Icc l b) : |u - a| ≤ H :=
      abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hi : ‖∫ u in a..t, P.E u‖ ≤ P.D₀ * C * (F.p + F.Q * H) * H := by
      have hp' : 0 ≤ P.D₀ * C * (F.p + F.Q * H) := by positivity
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := P.D₀ * C * (F.p + F.Q * H))
        (fun u hu => ?_)).trans (mul_le_mul_of_nonneg_left (hd t ht) hp')
      have hu' := uIcc_subset_Icc (show a ∈ Icc l b from ⟨hla, hab⟩) ht (uIoc_subset_uIcc hu)
      exact (P.hE_le u (hsub hu')).trans ((mul_le_mul_of_nonneg_left
        ((hrad u hu').2.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd u hu') hQ.le)) hC.le)) hD).trans_eq (by ring))
    dsimp only [E]
    exact (norm_add_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (by linarith only [hg t (hsub ht), hg a ha])) hi)
  refine P.hardpredict_physical_core Z hNZ hla hab hl hb hbZ hlen hya hva
    (mul_pos hc hQ) hM hE (fun t ht => ?_) hsmall hpert
    (hfull l a le_rfl hla hab) (hfull a b hla hab le_rfl)
  have h : c * (F.Q * |t - a|) ≤ c * (F.p + F.Q * |t - a|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) hc.le
  rw [mul_assoc]
  exact h.trans (hrad t ht).1

end Profile
end Passages
end
end CoulombR12
