import CoulombR12.Strong.Impulse

/-! Rank zero and rank one suffice to control the sum of physical
weights, even after the replacement on marked edges. -/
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
open Passages.Graph
open CoulombR3.Section4.Rates (Pair edgeConst singleton_mass twice_pairs)

theorem single (dp : 0 < D)
    (h : IsOrbit B y B.T P)
    (b : Passages.Marks.Before B.toVlasovBackground P u.Tbar u.A u.ψ u.ε Λ)
    (pr : controlled r B.toVlasovBackground u D Z hn (labels hn hc) P.t₁) :
    (∑ i, row P B u.A i) ≤ edgeConst D * (n:ℝ)^(1+r.δ) := by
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
  unfold row
  rw [twice_pairs _ (bulkWeight_symm _ _ _)]
  have m := reads (B:=V) tr h.finish.le u hn hc
  have bound (p : Pair n) : bulkWeight P B.T u.A p.val.1 p.val.2 ≤
      sums V u f P.t₁ (Pair.name p) :=
    (m _ _ p.property.ne).le.trans (tr.physical b (f (Pair.name p)))
  refine le_trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (s:=Finset.univ) (fun i _ => bound i)).trans (x.trans
      (mul_le_mul_of_nonneg_left (add_le_add (k 0 (by decide)) (k 1 le_rfl))
        (Real.exp_nonneg _)))) (by norm_num)) ?_
  unfold edgeConst
  nlinarith only [mul_le_mul_of_nonneg_right exp (Real.rpow_nonneg
    (Nat.cast_nonneg (α:=ℝ) n) (1+r.δ))]

end
end CoulombR12.Strong
