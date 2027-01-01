import CoulombR12.Strong.Physical

/-! Row impulses and the comparison with the original characteristics. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.FirstEquality
namespace CoulombR12.Strong
open Rates
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : IntervalBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
variable {t s : ℝ} {i₀ j₀ : Fin n} {M L N : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {u : Passages.Graph.Settings} {Λ : Finset ℝ}

def row (P : GroupSystem n) (B : IntervalBackground) (A : ℝ) (i : Fin n) :=
  ∑ j ∈ Finset.univ.erase i, bulkWeight P B.T A i j



def strong (r : Coordinates.Range) (B : IntervalBackground) (A : ℝ)
    (P : GroupSystem n) (i : Fin n) := bulkStrongNeighbors (bulkStrongGraph P B.T A r.β) i

lemma adj_strong : j₀ ∈ strong r B A P i₀ ↔
    i₀ ≠ j₀ ∧ P.N^r.β < bulkWeight P B.T A i₀ j₀ := by
  simp only [strong,bulkStrongNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

def traceFee (r : Coordinates.Range) (B : IntervalBackground) (A : ℝ) :=
  (2*bulkK0 r.β:ℝ) * bulkTraceConst B.toVlasovBackground r.β ^ 2 * A

lemma trace_nn (ap : 0 < A) (r : Coordinates.Range) (B : IntervalBackground) :
    0 ≤ traceFee r B A := by unfold traceFee; positivity

def impulse (r : Coordinates.Range) (B : IntervalBackground) (A : ℝ)
    (P : GroupSystem n) (i : Fin n) :=
  ∑ j ∈ strong r B A P i, bulkTraceConst B.toVlasovBackground r.β *
    Real.sqrt (A * Real.log n * bulkWeight P B.T A i j / n)

lemma impulse_nn (r : Coordinates.Range) (B : IntervalBackground) (A : ℝ)
    (P : GroupSystem n) (i : Fin n) : 0 ≤ impulse r B A P i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (bulkTraceConst_pos _ _).le (Real.sqrt_nonneg _)

lemma impulse_sq (h : IsOrbit B y B.T P) (n3 : 3 ≤ n) (ap : 0 < A) (i : Fin n)
    (card : (strong r B A P i).card < 2*bulkK0 r.β) :
    impulse r B A P i ^ 2 ≤ traceFee r B A * (Real.log n / n) * row P B A i := by
  let J := strong r B A P i
  let w := bulkWeight P B.T A i
  let c := bulkTraceConst B.toVlasovBackground r.β
  have lg := zero_lt_one.trans (one_lt_log_of_three_le (show (3:ℝ) ≤ n by exact_mod_cast n3))
  have w0 (j : Fin n) (hj : j ∈ Finset.univ.erase i) : 0 ≤ w j :=
    bulkWeight_nonneg_of_physical _ _ _ _ _ h ap n3 i j (Finset.mem_erase.mp hj).1.symm
  have sub : J ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.mpr ⟨(adj_strong.mp hj).1.symm,Finset.mem_univ _⟩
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

lemma by_impulse {J : Finset (Fin n)}
    (h : IsOrbit B y B.T P) (i : Fin n) (hi : i ∉ J) (n3 : 3 ≤ n)
    (cg : 0 ≤ C) (dp : 0 ≤ D) (l : 0 ≤ L)
    (rem : ∀ t ∈ Icc 0 B.T, ‖bulkRemainderIntegral B.toVlasovBackground P i J t‖ ≤
      C * bulkRho n γ t) (small : ∀ t ∈ Icc 0 B.T, C * bulkRho n γ t ≤ L)
    (imp : ∀ t ∈ Icc 0 B.T, (∑ j ∈ J, P.I_int i j (Icc 0 t)) ≤ D) :
    ∀ t ∈ Icc 0 B.T, atTime B y i t ≤ gronwall B * (L + D) := by
  have lg := one_lt_log_of_three_le (show (3:ℝ) ≤ n by exact_mod_cast n3)
  have mh : probeH n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos lg.le (by norm_num)
  have b := B.hL0
  let K := 1+B.L0*Real.exp B.L0
  have kp : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have pq := show 0 ≤ K from zero_le_one.trans kp
  have md : L+D ≤ K*(L+D) := le_mul_of_one_le_left (by positivity) kp
  have q (t : ℝ) (ht : t ∈ Icc 0 B.T) :=
    (norm_integral_bulkPairForce_sum_le h i J hi ht.1 ht.2).trans (imp t ht)
  have x (u : ℝ) (hu : u ∈ Icc 0 B.T) :
      ‖P.x i u - (trial B n).Y i u y‖ ≤ K*(L+D) := by
    apply (bulk_shift_bound_of_remainder_and_impulse h i J hi (by omega) B.hT.le
      le_rfl B.hT_le_one cg dp rem q u hu).trans
    apply mul_le_mul_of_nonneg_left _ pq
    refine add_le_add_left ?_ _
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right cg mh)
      (show 0 ≤ bulkRho n γ u by unfold bulkRho; positivity)) (small u hu)
  intro t ht
  have a : ‖bulkRemainderIntegral B.toVlasovBackground P i ∅ t‖ ≤ K*(L+D) := by
    rw [bulkRemainderIntegral_eq_add_of_subset h i (Finset.empty_subset J) hi ht]
    simp only [Finset.notMem_empty,not_false_eq_true,Finset.filter_true]
    exact (norm_add_le _ _).trans ((add_le_add ((rem t ht).trans (small t ht)) (q t ht)).trans md)
  have v := fan_nonexceptional_velocity h i ht (by positivity)
    (fun u hu => x u ⟨hu.1,hu.2.trans ht.2⟩) a
  unfold atTime
  rw [realized h ht, residual_eq h i ht]
  apply le_trans (add_le_add (add_le_add (x t ht) v) a)
  unfold gronwall K
  exact le_of_eq (by ring)

lemma error_bound (h : ∀ t ∈ Icc 0 B.T, atTime B y i₀ t ≤ C) :
    (∀ t ∈ Icc 0 B.T, atTime B y i₀ t ≤ error B y i₀) ∧
    error B y i₀ ≤ C := by
  have a : ∀ x ∈ atTime B y i₀ '' Icc 0 B.T, x ≤ C := by
    rintro _ ⟨t,h',rfl⟩
    exact h t h'
  exact ⟨fun t ht => le_csSup ⟨C,a⟩ ⟨t,ht,rfl⟩,csSup_le
    ((nonempty_Icc.mpr B.hT.le).image _) a⟩

end
end CoulombR12.Strong
