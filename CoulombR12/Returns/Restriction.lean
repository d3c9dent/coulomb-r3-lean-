import CoulombR12.Returns.Mass

/-! Discarding atypical initial phases without changing the law.
Only a fixed finite family of subpower losses may be multiplied. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns
open CoulombR3.Section2.Particles
open CoulombR3.Section4.Averages (copies sample_ae)
open CoulombR3.Section4.Main (iid)
variable {μ : Measure PhasePoint} {W : Weights} {n : ℕ} {k a b : ℝ}

theorem Subpower.const (a : ℝ) : Subpower (fun _ => a) :=
  fun _ h => ((tendsto_rpow_atTop h).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop a)

theorem Subpower.mul {u v : ℕ → ℝ} (h : Subpower u) (g : Subpower v)
    (hv : ∀ n, 0 ≤ v n) : Subpower (fun n => u n * v n) := by
  intro d hd
  filter_upwards [h _ (half_pos hd),g _ (half_pos hd),eventually_gt_atTop 0] with n i j hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  exact (mul_le_mul i j (hv n) (by positivity)).trans_eq
    (by rw [← Real.rpow_add p,add_halves])

theorem Subpower.rpow {u : ℕ → ℝ} (h : Subpower u) (hp : ∀ n, 0 ≤ u n) (hk : 0 ≤ k) :
    Subpower (fun n => u n ^ k) := by
  rcases hk.eq_or_lt with e | hk
  · subst k
    simpa using Subpower.const 1
  intro d hd
  filter_upwards [h _ (div_pos hd hk)] with n a
  refine (Real.rpow_le_rpow (hp n) a hk.le).trans_eq ?_
  rw [← Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ hk.ne']

theorem Subpower.prod {ι : Type*} (s : Finset ι) {u : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Subpower (u i)) (hp : ∀ i ∈ s, ∀ n, 0 ≤ u i n) :
    Subpower (fun n => ∏ i ∈ s, u i n) := by
  induction s using Finset.induction_on with
  | empty => simpa using Subpower.const 1
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h hp
    simp only [Finset.prod_insert hi]
    exact h.1.mul (ih h.2 hp.2) (fun n => Finset.prod_nonneg fun j hj => hp.2 j hj n)

theorem Subpower.absorb {u : ℕ → ℝ} (h : Subpower u) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => max 0 (u n) * (n:ℝ)^(-δ)) atTop (𝓝 0) := by
  have g := ((tendsto_rpow_atTop (half_pos hd)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ g
  filter_upwards [h _ (half_pos hd),eventually_gt_atTop 0] with n a hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_trans (mul_le_mul_of_nonneg_right (max_le (by positivity) a)
    (Real.rpow_nonneg p.le (-δ)))
  change _ ≤ ((n:ℝ)^(δ/2))⁻¹
  rw [←Real.rpow_add p,show δ/2 + -δ = -(δ/2) by ring,Real.rpow_neg p.le]

namespace Threshold
variable (S : Threshold W μ)

def bad (n : ℕ) := {x : State n | ∃ i, W.θ (x i) ≤ S.s n}

theorem bad_eq (n : ℕ) : S.bad n = ⋃ i : Fin n, (eval i) ⁻¹' low W (S.s n) := by
  ext
  simp [bad,low]

theorem bad_meas (n : ℕ) : MeasurableSet (S.bad n) := by
  rw [S.bad_eq]
  exact MeasurableSet.iUnion fun i => (low_meas _ _).preimage (measurable_pi_apply i)

theorem bad_probability [IsProbabilityMeasure μ] (hn : 0 < n) :
    (copies μ n).real (S.bad n) ≤ (n:ℝ)^(-19:ℝ) := by
  rw [S.bad_eq]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ _i : Fin n, (n:ℝ)^(-20:ℝ) := Finset.sum_le_sum fun i _ => by
      rw [(measurePreserving_eval (fun _ : Fin n => μ) i).measureReal_preimage
        (low_meas W (S.s n)).nullMeasurableSet]
      exact S.small n hn
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,
        ← Real.rpow_add_one p.ne']
      norm_num

theorem keep {x : State n} (hx : x ∉ S.bad n) (i : Fin n) : S.s n < W.θ (x i) :=
  lt_of_not_ge fun h => hx ⟨i,h⟩

theorem cost (hc : 0 ≤ a) (hk : 0 ≤ k) :
    Subpower (fun n => (a / S.s n)^k) := by
  simp only [div_eq_mul_inv]
  apply ((Subpower.const a).mul S.slow (fun n => (inv_nonneg.mpr (S.pos n).le))).rpow _ hk
  intro n
  exact mul_nonneg hc (inv_nonneg.mpr (S.pos n).le)

theorem beats (hk : 0 ≤ k) (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b * (n:ℝ)^(-a) ≤ (S.s n)^k := by
  have d := S.slow.rpow (fun n => inv_nonneg.mpr (S.pos n).le) hk
  have g := (Subpower.const b).mul d
    (fun n => Real.rpow_nonneg (inv_nonneg.mpr (S.pos n).le) _)
  filter_upwards [g a ha,eventually_gt_atTop 0] with n h hn
  have p := S.pos n
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.inv_rpow p.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h
  rw [Real.rpow_neg np.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  exact h

end Threshold

theorem initial_restriction {p : PhasePoint → ℝ} [IsProbabilityMeasure (phaseDensity p)]
    (h : massCondition W (phaseDensity p)) :
    ∃ S : Threshold W (phaseDensity p), ∀ n : ℕ, 0 < n →
      MeasurableSet (S.bad n) ∧ (iid p n).real (S.bad n) ≤ (n:ℝ)^(-19:ℝ) :=
  ⟨threshold h,fun n hn => ⟨(threshold h).bad_meas n,(threshold h).bad_probability hn⟩⟩

end Returns
end
end CoulombR12
