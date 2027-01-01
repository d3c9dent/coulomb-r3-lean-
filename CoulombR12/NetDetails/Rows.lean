import CoulombR12.NetDetails.Sized

/-! Cardinality after including all group sizes and all distinguished labels. The table can be chosen before drawing the sample. -/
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

abbrev Rows (M : Fin (K+1) → ℕ) := Σ k : Fin (K+1), Fin (M k) × Fin k.val

theorem count (M : Fin (K+1) → ℕ) (h : ∀ k, (M k:ℝ) ≤ C) :
    (Fintype.card (Rows M) : ℝ) ≤ ((K:ℝ)+1)^2*C := by
  unfold Rows
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_sum,Nat.cast_mul]
  calc
    _ ≤ ∑ _ : Fin (K+1), C*((K:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul (h k) (by exact_mod_cast k.isLt.le) (by positivity)
        ((Nat.cast_nonneg _).trans (h k))
    _ = _ := by simp; ring

theorem pack (h : ∀ k ≤ K, Sized B K n R s C D k)
    (e : ((K:ℝ)+1)^2 * Real.exp (D*(probeLog n)^2) ≤ Real.exp ((D+1)*(probeLog n)^2)) :
    Nonempty (Table B K n R s C (D+1)) := by
  have z (k : Fin (K+1)) := h k.val (Nat.le_of_lt_succ k.isLt)
  unfold Sized at z
  choose M F u using z
  let f : Rows M → Representative B K n R s := fun p =>
    ⟨p.1.val,(F p.1 p.2.1).toGroupSystem,(u p.1).2.1 p.2.1,p.2.2⟩
  let w := Fintype.equivFin (Rows M)
  refine ⟨⟨_,fun i => f (w.symm i),(count M (fun k => (u k).1)).trans e,?_⟩⟩
  intro k P hp i
  let l : Fin (K+1) := ⟨k,Nat.lt_succ_of_le hp.labels⟩
  obtain ⟨j,x,v⟩ := (u l).2.2 P hp i
  refine ⟨w ⟨l,j,i⟩,?_⟩
  rw [w.symm_apply_apply]
  exact ⟨x,v⟩

/-- The table includes all k, all class patterns and all choices of the distinguished member.
The same two constants work for every permitted scale and prefix. -/
theorem representatives (B : VlasovBackground) (K : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ γ : ℝ, 0 < γ → γ < 1/20 →
      ∀ᶠ n : ℕ in atTop, ∀ R : ℝ,
        (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R → R ≤ (n:ℝ)^(-(1/2:ℝ)+2*γ) →
        ∀ s ∈ Icc 0 B.T, Nonempty (Table B K n R s C D) := by
  obtain ⟨C,D,cp,dp,u⟩ := by_size B K
  obtain ⟨N,e⟩ := probe_exists_N0_poly_mul_exp_le (((K:ℝ)+1)^2) (by positivity) 0 D
  refine ⟨C,D+1,cp,by positivity,?_⟩
  intro γ a b
  filter_upwards [eventually_ge_atTop N,u γ a b] with n nn h
  intro R l q s st
  refine pack (h R l q s st) ?_
  simpa [probeLog] using e n nn

end
end CoulombR12.NetDetails
