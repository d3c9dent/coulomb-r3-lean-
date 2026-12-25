import CoulombR3.Section4.RatesGronwall
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section4.Rates
open Section1 Section2 Section2.Sync Section2.Particles Section3
open Section3.Diagonal Section3.Orbit Section3.Coordinates
open Section3.FirstEquality Section3.Specification Section3.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : ExtendedBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size

open SimpleGraph Stop
variable {f : Sym2 (Fin n) → LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {v : Sym2 (Fin n) → ℝ} {u : Fin n → Fin n → ℝ}
    {M L N : ℝ} {m : ℕ} {w : Sym2 (Fin n) → Fin m → ℝ}

variable {t s : ℝ} {i₀ j₀ : Fin n}


def traceFee (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) :=
  (2*bulkK0 r.β:ℝ) * bulkTraceConst B.toVlasovBackground r.β ^ 2 * A

lemma trace_nn (ap : 0 < A) (r : Coordinates.Range) (B : ExtendedBackground) :
    0 ≤ traceFee r B A := by unfold traceFee; positivity

def impulse (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (P : GroupSystem n) (i : Fin n) :=
  ∑ j ∈ Restoration.strong r B A P i, bulkTraceConst B.toVlasovBackground r.β *
    Real.sqrt (A * Real.log n * bulkWeight P B.T A i j / n)

lemma impulse_nn (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (P : GroupSystem n) (i : Fin n) : 0 ≤ impulse r B A P i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (bulkTraceConst_pos _ _).le (Real.sqrt_nonneg _)

lemma impulse_sq (h : IsOrbit B y B.T P) (n3 : 3 ≤ n) (ap : 0 < A) (i : Fin n)
    (card : (Restoration.strong r B A P i).card < 2*bulkK0 r.β) :
    impulse r B A P i ^ 2 ≤ traceFee r B A * (Real.log n / n) * row P B A i := by
  let J := Restoration.strong r B A P i
  let w := bulkWeight P B.T A i
  let c := bulkTraceConst B.toVlasovBackground r.β
  have lg := zero_lt_one.trans (one_lt_log_of_three_le (show (3:ℝ) ≤ n by exact_mod_cast n3))
  have w0 (j : Fin n) (hj : j ∈ Finset.univ.erase i) : 0 ≤ w j :=
    bulkWeight_nonneg_of_physical _ _ _ _ _ h ap n3 i j (Finset.mem_erase.mp hj).1.symm
  have sub : J ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.mpr ⟨(Restoration.adj_strong.mp hj).1.symm,Finset.mem_univ _⟩
  have rw0 : 0 ≤ ∑ j ∈ J, w j := Finset.sum_nonneg fun j hj => w0 j (sub hj)
  have cd : (J.card:ℝ) ≤ 2*bulkK0 r.β := by exact_mod_cast card.le
  have cs := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ))
    (fun j => c * Real.sqrt (A * Real.log n * w j / n))
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
  apply cs.trans
  have id : (∑ j ∈ J, (c * Real.sqrt (A * Real.log n * w j / n))^2) =
      c^2*A*(Real.log n / n)*(∑ j ∈ J, w j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := w0 j (sub hj)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [id]
  have bound : (∑ j ∈ J, w j) ≤ row P B A i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun j hj _ => w0 j hj
  calc
    _ ≤ (2*bulkK0 r.β:ℝ) * (c^2*A*(Real.log n / n)*row P B A i) := by gcongr
    _ = _ := by unfold traceFee c; ring

end
end CoulombR3.Section4.Rates
