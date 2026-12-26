import CoulombR3.Section2.TowerUnique
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

open Box
variable {R L T : ℝ} {p : PhasePoint → ℝ}

theorem flatten {f : X → Y} (j : J n D C f) (hc : 0 ≤ C) (hd : 1 ≤ D) :
    J n 1 (C*D^n) f := by
  induction n generalizing Y C with
  | zero => rw [pow_zero,mul_one]; exact base.mpr j.lip
  | succ n ih =>
    obtain ⟨a,b,c⟩ := succ.mp j
    refine succ.mpr ⟨a,fun x => (b x).trans (le_mul_of_one_le_right hc (one_le_pow₀ hd)),?_⟩
    rw [mul_one,pow_succ',← mul_assoc]
    exact ih c (mul_nonneg hc (zero_le_one.trans hd))

theorem convergence (a : Seed p R L) (hk : K R L*T ≤ 1/2)
    {f : ℝ → PhasePoint → ℝ} (h : Mild p R L T f) (t) (ht : t ∈ Icc 0 T) (z) :
    Tendsto (fun i => iter a hk i t z) atTop (𝓝 (f t z)) := by
  obtain ⟨g,b,he,hr⟩ := a.limit_exists hk
  rw [← Mild.unique a hk ⟨b,he⟩ h t ht]
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [dist_eq_norm]; exact hr i t ht z)
    (vanishes L)

theorem phase_limit (a : Seed p R L) (hk : K R L*T ≤ 1/2)
    {f : ℝ → PhasePoint → ℝ} (h : Mild p R L T f) (hp : Jet.Smooth p)
    (t) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (f t) := by
  apply smooth_limit _ (convergence a hk h t ht)
  intro k
  obtain ⟨m,hm⟩ := of_smooth hp k
  obtain ⟨d,c,_,_,b⟩ := window a hk (ht.1.trans ht.2) hm
  exact ⟨d,c,fun i => b i t ht⟩

open Scaled
theorem global_bound (P : First T)
    (h : J n 1 M (P.f 0)) : ∃ B, ∀ t ∈ Icc 0 T, J n 1 B (P.f t) := by
  let R := 4 * P.c₀
  let L := max 1 (2 * P.cf)
  have hr : P.c₀ ≤ R := by unfold R; linarith [P.hc₀]
  have hl : P.cf ≤ L := by unfold L; linarith [P.hcf,le_max_right (1:ℝ) (2*P.cf)]
  have a (s : ℝ) (hs : s ∈ Icc 0 T) : Seed (P.f s) R L := by
    refine ⟨by unfold R; linarith [P.hc₀],le_max_left ..,P.jet.toCompactJet.slice hs,
      fun z => (P.jet.bd s hs z).trans hl,fun z hz => (P.jet.supp s hs z hz).trans
        (by unfold R; linarith),?_⟩
    intro z w
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (P.phaseDeriv s hs y).hasFDerivWithinAt)
      (fun y _ => (P.derivBound s hs y).trans (by unfold L; linarith [le_max_right (1:ℝ) (2*P.cf)]))
      convex_univ (mem_univ w) (mem_univ z)
  let δ := radius R L
  have hp : 0 < δ := Scaled.positive R L
  have step (m : ℕ) : ∃ B, ∀ t ∈ Icc 0 T, t ≤ m*δ → J n 1 B (P.f t) := by
    induction m with
    | zero =>
      refine ⟨M,?_⟩
      intro t he hle
      rw [le_antisymm (by simpa using hle : t ≤ 0) he.1]
      exact h
    | succ m ih =>
      obtain ⟨B,hB⟩ := ih
      let s := (m:ℝ)*δ
      by_cases hs : s ≤ T
      · have hs' : s ∈ Icc 0 T := ⟨by unfold s; positivity,hs⟩
        let d := min δ (T-s)
        have hd : 0 ≤ d := le_min hp.le (sub_nonneg.mpr hs)
        have he : s+d ≤ T := by unfold d; linarith [min_le_right δ (T-s)]
        have hk : K R L*d ≤ 1/2 := short (min_le_left ..)
        have H := First.shifted P hs'.1 he hr hl
        obtain ⟨D,C,hD,hC,j⟩ := window (a s hs') hk hd (hB s hs' le_rfl)
        refine ⟨max B (C*D^n),?_⟩
        intro t ht' k
        by_cases e : t ≤ s
        · exact (hB t ht' e).mono (le_max_left ..) zero_le_one
        have htd : t-s ∈ Icc 0 d := by
          rw [Nat.cast_succ] at k
          exact ⟨sub_nonneg.mpr (le_of_not_ge e),le_min (by unfold s; linarith) (by linarith [ht'.2])⟩
        have hj := J.closed (fun i => j i _ htd) (convergence (a s hs') hk H _ htd)
        have hw := (flatten hj (zero_le_one.trans hC) hD).mono (le_max_right B _) zero_le_one
        simpa [First.shift] using hw
      exact ⟨B,fun t he _ => hB t he (he.2.trans (le_of_not_ge hs))⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (T/δ)
  obtain ⟨B,b⟩ := step m
  exact ⟨B,fun t he => b t he (he.2.trans ((div_lt_iff₀ hp).mp hm).le)⟩

theorem phase_smooth (P : ClassicalDensity T) (hp : Jet.Smooth (P.f 0))
    (t) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (P.f t) := by
  apply contDiff_infty.mpr
  intro k
  obtain ⟨_,b⟩ := of_smooth hp k
  obtain ⟨_,j⟩ := global_bound (first P) b
  exact (j t ht).regular
end
end CoulombR3.Section2.Background.Picard.Tower

