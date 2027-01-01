import CoulombR12.RestorationDetails.Primitive

/-! Exact length and the factor two for a primitive from zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RestorationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Restore
open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate)
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}

open Restoration (phase_nn err_c reach_time stepTime length edge_cross)

variable {s₀ u₀ : ℝ}

/-- Track the exact total travel time including the final segment. -/
theorem travel_time (T : Twin P Q) (fit : duration P Q ≤ B.T)
    (a : s₀ ∈ common P Q) (t : u₀ ∈ common P Q)
    (v : ℕ → Fin n) (f m : ℕ → ℝ)
    (h : ∀ i ≤ k, ∀ r ∈ common P Q, ‖resid B P Q (v i) 0 r‖ ≤ D)
    (fi : ∀ i < k, f i ∈ common P Q)
    (cross : ∀ i < k, distE P Q (v i) (v (i+1)) (f i) ≤ m i)
    : err P Q (v k) u₀ ≤
        Real.exp (rate B*((∑ i ∈ Finset.range k, length s₀ f i)+|u₀-stepTime s₀ f k|)) *
          (err P Q (v 0) s₀ + 2*((k:ℝ)+1)*D + ∑ i ∈ Finset.range k, m i) := by
  have p := (norm_nonneg _).trans (h 0 (Nat.zero_le _) _ a)
  let z := fun i => err P Q (v i) (stepTime s₀ f i)
  have z₀ : 0 ≤ z 0 := phase_nn ..
  have b (i) (hi : i < k) : 0 ≤ m i :=
    le_trans (by unfold distE; positivity) (cross i hi)
  have p' := rate_nn B
  have q := gronwall_chain_bound p' p k z (length s₀ f) m z₀ (fun _ _ => abs_nonneg _) b
    (fun i hi => by
      have u := move_from_zero T fit (h i hi.le) (reach_time a fi hi.le) (fi i hi)
      have s : stepTime s₀ f (i+1) = f i := by simp [stepTime]
      unfold z
      rw [s]
      apply (edge_cross ..).trans
      apply add_le_add _ (cross i hi)
      exact u)
  have last := reach_time a fi (le_refl k)
  refine (move_from_zero T fit (h k le_rfl) last t).trans ?_
  let L := ∑ i ∈ Finset.range k, length s₀ f i
  have cap : 1 ≤ Real.exp (rate B*L) :=
    Real.one_le_exp (mul_nonneg p' (Finset.sum_nonneg (fun i _ => abs_nonneg _)))
  rw [mul_add (rate B),Real.exp_add,mul_comm (Real.exp (rate B*L)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change z k + 2*D ≤ Real.exp (rate B*L) * (z 0 + 2*((k:ℝ)+1)*D + _)
  linarith only [q,mul_le_mul_of_nonneg_right cap p]

end
end CoulombR12.RestorationDetails
