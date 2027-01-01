import CoulombR12.Passages.Retained

/-! A shell which does not have a heavy neighbour controls the
sum of both primitive suprema. The implication for the first three
tests uses the ATG dyadic decomposition. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Individual

def AtScale {N : ℕ} {P : GroupSystem N} (B : VlasovBackground) (e : LocalEdge P) (ε : ℝ) :=
  ∃ u ∈ Icc 0 P.t₁, signal B e P.t₁ ≤ ε * P.qScale e.left e.right u

/-- Smallness on an occupied shell, deduced from the two bulk bounds
with explicit numerical thresholds. -/
theorem occupied {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P)
    {β A₀ Tbar R ε : ℝ} (params : LocalTestParams)
    (hN3 : 3 ≤ N) (hA₀ : 0 < A₀) (hTbar : 0 < Tbar) (hε : 0 ≤ ε)
    {G : SimpleGraph (Fin N)}
    (hcomp : ∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β)
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (hrem : ∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
      ‖bulkRemainderIntegral B P i A t‖ ≤ R)
    (hR : 2 * R ≤ ε / 4 * P.N ^ (-(1 / 3 : ℝ)))
    (htrace : (2 * (bulkK0 β : ℝ) * bulkTraceConst B β) *
      Real.sqrt (A₀ * Real.log P.N * P.N ^ (-params.rho)) ≤ ε / 4)
    (e : LocalEdge P) (n : ℕ) (hne : (e.scaleWindow n).Nonempty)
    (hweight : ∀ f : LocalEdge P, e.Adj f → (f.omega B.T Tbar A₀).real univ ≤
      P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2)
    :
    signal B e P.t₁ ≤ ε * (LocalEdge.dyadicScale n / 2) := by
  obtain ⟨u, hu⟩ := hne
  let q := LocalEdge.dyadicScale n
  have hq : 0 < q := by unfold q LocalEdge.dyadicScale; positivity
  have hs : 0 ≤ P.t₁ := hP.2.2.1 ▸ P.ht
  have hu' : min P.t₁ (max u 0) ∈ Icc 0 P.t₁ :=
    ⟨le_min hs (le_max_right ..), min_le_left ..⟩
  have hfloor := (localPair_trace_of_bulk hP hN3 hA₀ hgroups e.property.2.2 hu').1.trans hu.2
  have hrem' := hR.trans (mul_le_mul_of_nonneg_left hfloor (by positivity))
  have hcor := both hP hN3 hA₀ hTbar hcomp hgroups hrem e hweight
  have hN := P.hN
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hLog := log_pos_of_three_le hN3P
  have hpow : P.N ^ (1 - params.rho) / P.N = P.N ^ (-params.rho) := by
    conv_lhs => arg 2; rw [← Real.rpow_one P.N]
    rw [← Real.rpow_sub hN]
    congr 1
    ring
  have hr : A₀ * Real.log P.N * (P.N ^ (1 - params.rho) * q ^ 2) / P.N =
      (A₀ * Real.log P.N * P.N ^ (-params.rho)) * q ^ 2 := by
    rw [← hpow]
    ring
  change _ ≤ ε * (q / 2)
  change _ ≤ 2 * R + (2 * (bulkK0 β : ℝ) * bulkTraceConst B β) *
      Real.sqrt (A₀ * Real.log P.N * (P.N ^ (1 - params.rho) * q ^ 2) / P.N) at hcor
  rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq hq.le] at hcor
  have htr := mul_le_mul_of_nonneg_right htrace hq.le
  linarith only [hcor, hrem', htr]

theorem classification {N : ℕ} {P : GroupSystem N}
    {params : LocalTestParams} {T Tbar A₀ ε : ℝ} {B : VlasovBackground}
    (h : NoStrictFirstThree P params T Tbar A₀)
    (h0 : P.t₀ = 0) (hT : 0 < T) (hN3 : 3 ≤ P.N) (hε : 0 ≤ ε)
    (hcountW : ((⌈Real.logb 2 P.N⌉₊ + 1 : ℕ) : ℝ) < P.N ^ params.lam)
    (hcountD : ((⌈Real.logb 2 P.N⌉₊ + 1 : ℕ) : ℝ) ≤ P.N ^ (params.a / 2))
    (htree : ∀ e f : LocalEdge P, e.Adj f →
      (e.omega T Tbar A₀).real univ * (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 + params.deltaStar))
    (hprimitive : ∀ e : LocalEdge P, ∀ n : ℕ, (e.scaleWindow n).Nonempty →
      (∀ f : LocalEdge P, e.Adj f →
        (f.omega T Tbar A₀).real univ ≤ P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2) →
      signal B e P.t₁ ≤ ε * (LocalEdge.dyadicScale n / 2)) :
    (∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega T Tbar A₀).real univ →
      AtScale B e ε) ∧
    (∀ e : LocalEdge P, AtScale B e ε ∨ (e.dStar Tbar).real univ ≤ P.N ^ (-params.a / 2) ∨
      ((e.omega T Tbar A₀).real univ ≤ P.N ^ (4 * params.sigma) ∧
        e.outsideMass T Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ)))) := by
  have hN := P.hN
  have hN1 : 1 < P.N := by linarith
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hnoniso (e : LocalEdge P) (he : ¬ AtScale B e ε)
      (n : ℕ) (hn : 0 < (e.omega T Tbar A₀).real (e.scaleWindow n) ∨
        0 < (e.dStar Tbar).real (e.scaleWindow n)) :
      ∃ f : LocalEdge P, e.Adj f ∧
        P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2 < (f.omega T Tbar A₀).real univ := by
    by_contra! hno
    have hne : (e.scaleWindow n).Nonempty := by
      by_contra hn'
      have he' := Set.not_nonempty_iff_eq_empty.mp hn'
      simp only [he', measureReal_empty, lt_self_iff_false, or_self] at hn
    obtain ⟨u, hu⟩ := hne
    let t₀ := min P.t₁ (max u 0)
    have ht₀ : t₀ ∈ Icc 0 P.t₁ := ⟨le_min hs (le_max_right ..), min_le_left ..⟩
    have hq : LocalEdge.dyadicScale n / 2 ≤ P.qScale e.left e.right t₀ :=
      (show LocalEdge.dyadicScale n / 2 < P.qScale e.left e.right t₀ from hu.1).le
    exact he ⟨t₀, ht₀,
      (hprimitive e n ⟨u, hu⟩ hno).trans (mul_le_mul_of_nonneg_left hq hε)⟩
  have hwSum (e : LocalEdge P)
      (he : ∀ n, (e.omega T Tbar A₀).real (e.scaleWindow n) ≤ P.N ^ params.lam) :
      (e.omega T Tbar A₀).real univ < P.N ^ params.lam * P.N ^ params.lam := by
    let : IsFiniteMeasure (e.omega T Tbar A₀) :=
      ⟨lt_top_iff_ne_top.2 (e.omega_finite h0 hT hN3)⟩
    exact (e.sum_scaleWindow_bound h0 hN1.le _ he).trans_lt
      (mul_lt_mul_of_pos_right hcountW (Real.rpow_pos_of_pos hN _))
  have hdHigh (e : LocalEdge P) (he : P.N ^ (-params.a / 2) < (e.dStar Tbar).real univ)
      (hsmall : ∀ n, LocalEdge.dyadicScale n ≤ P.N ^ (-params.sigma) →
        (e.dStar Tbar).real (e.scaleWindow n) ≤ P.N ^ (-params.a)) :
      ∃ n, 0 < (e.dStar Tbar).real (e.scaleWindow n) ∧
        P.N ^ (-params.sigma) < LocalEdge.dyadicScale n := by
    by_contra! hno
    have hbound (n : ℕ) : (e.dStar Tbar).real (e.scaleWindow n) ≤ P.N ^ (-params.a) := by
      by_cases hn : LocalEdge.dyadicScale n ≤ P.N ^ (-params.sigma)
      · exact hsmall n hn
      · by_contra! hgt
        exact hn (hno n ((Real.rpow_pos_of_pos hN _).trans hgt))
    let : IsFiniteMeasure (e.dStar Tbar) := ⟨lt_top_iff_ne_top.2 (e.dStar_finite h0)⟩
    have hsum := (e.sum_scaleWindow_bound h0 hN1.le _ hbound).trans
      (mul_le_mul_of_nonneg_right hcountD (Real.rpow_nonneg hN.le _))
    rw [← Real.rpow_add hN, show params.a / 2 + -params.a = -params.a / 2 by ring] at hsum
    exact (not_le_of_gt he) hsum
  obtain ⟨ha, hclass, _⟩ := proposition_2_4_local_a LocalEdge.Adj params hN1 le_rfl
    (fun e => (e.omega T Tbar A₀).real univ) (fun e => (e.dStar Tbar).real univ)
    (fun e => e.outsideMass T Tbar A₀) (fun _ => measureReal_nonneg)
    (fun e => AtScale B e ε) ℕ LocalEdge.dyadicScale
    (fun e n => (e.omega T Tbar A₀).real (e.scaleWindow n))
    (fun e n => (e.dStar Tbar).real (e.scaleWindow n)) hnoniso hwSum hdHigh htree
    (fun e f n hef => h.weight e f hef n) (fun e f n hef => h.slow e f hef n) h.spread
  exact ⟨ha, hclass⟩

end Individual
end Passages
end
end CoulombR12
