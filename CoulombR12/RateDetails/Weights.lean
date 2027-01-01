import CoulombR12.Strong.Full

/-! Retain the sum on unordered pairs, including the intermediate modified weights and the exact exponential multiplier of the first two ranks. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RateDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Sync CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section3.FirstEquality
open CoulombR12.Rates CoulombR12.Strong
open Passages.Graph
open CoulombR3.Section4.Rates (Pair edgeConst singleton_mass twice_pairs)
variable {n k : ℕ} {D Z ε η γ d c C τ : ℝ} {B : IntervalBackground} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {u : Passages.Graph.Settings} {Λ : Finset ℝ}
set_option linter.unusedSectionVars false

def pairs (P : GroupSystem n) (B : IntervalBackground) (u : Settings) :=
  ∑ p : Pair n, bulkWeight P B.T u.A p.val.1 p.val.2

def markedSum (P : GroupSystem n) (B : IntervalBackground) (u : Settings)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∑ p : Pair n, sums B.toVlasovBackground u (labels hn hc) P.t₁ (Pair.name p)

def enlarged (P : GroupSystem n) (B : IntervalBackground) (u : Settings)
    (D Z : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Real.exp (1/(D^2*Real.log n)) *
    (rank B.toVlasovBackground u D Z hn (labels hn hc) 0 P.t₁ +
     rank B.toVlasovBackground u D Z hn (labels hn hc) 1 P.t₁)

theorem weights (dp : 0 < D)
    (h : IsOrbit B y B.T P)
    (b : Passages.Marks.Before B.toVlasovBackground P u.Tbar u.A u.ψ u.ε Λ)
    (pr : controlled r B.toVlasovBackground u D Z hn (labels hn hc) P.t₁) :
    pairs P B u ≤ markedSum P B u hn hc ∧
    markedSum P B u hn hc ≤ enlarged P B u D Z hn hc ∧
    enlarged P B u D Z hn hc ≤ 2 * Real.exp (1/D^2) * (n:ℝ)^(1+r.δ) := by
  have tr : Setup P := ⟨b.h0,b.three⟩
  have old : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have lg := (one_lt_log_of_three_le (show (3:ℝ) ≤ n by exact_mod_cast hn)).le
  let f := labels hn hc
  let V := B.toVlasovBackground
  have endT := right_mem_Icc.mpr b.pos.le
  have nn : ∀ j, 0 ≤ sums V u f P.t₁ j := fun j => (tr.total_pos V u (f j) endT).le
  have sn : ∀ j i, 0 ≤ Passages.Graph.stamps V u hn f P.t₁ j i := fun _ _ => measureReal_nonneg
  have st : ∀ j, ∑ i, Passages.Graph.stamps V u hn f P.t₁ j i = sums V u f P.t₁ j :=
    fun j => tr.sum_stamps V u (f j) endT _
  have x := singleton_mass D Z (Real.log n) (flags V u.ψ f)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le old) u.ζ) nn sn st
  have k (j : ℕ) (w : j ≤ 1) : rank V u D Z hn f j P.t₁ ≤ (n:ℝ)^(1+r.δ) := by
    have v : 100 ≤ r.R := (rank_range29 r.hk r.hd (r.hd'.trans r.hu)).2.1
    refine (pr j (by omega)).trans (Real.rpow_le_rpow_of_exponent_le old ?_)
    have anti : StrictAnti (rankThreshold r.K r.δ) := strictAnti_nat_of_succ_lt
      fun x => sub_pos.mp (rank_step29 r.hk r.hd (r.hd'.trans r.hu) x).1
    exact (anti.antitone (Nat.zero_le j)).trans_eq (by simp [rankThreshold])
  have exp : Real.exp (1/(D^2*Real.log n)) ≤ Real.exp (1/D^2) :=
    Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (sq_nonneg _) lg))
  have m := reads (B:=V) tr h.finish.le u hn hc
  have bound (p : Pair n) : bulkWeight P B.T u.A p.val.1 p.val.2 ≤
      sums V u f P.t₁ (Pair.name p) :=
    (m _ _ p.property.ne).le.trans (tr.physical b (f (Pair.name p)))
  refine ⟨Finset.sum_le_sum (fun i _ => bound i),x,?_⟩
  have y₀ := k 0 (by decide)
  have y₁ := k 1 le_rfl
  refine (mul_le_mul_of_nonneg_left (add_le_add y₀ y₁) (Real.exp_nonneg _)).trans ?_
  rw [← two_mul, mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exp (by norm_num))
    (by positivity)

theorem row_sum (P : GroupSystem n) (B : IntervalBackground) (u : Settings) :
    (∑ i, row P B u.A i) = 2*pairs P B u := twice_pairs _ (bulkWeight_symm _ _ _)

end
end CoulombR12.RateDetails
