import CoulombR12.Strong.Impulse

/-! The bulk estimates applied directly to the original sample.
A comparison with the phase of each independent label is retained. -/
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
open TreeVolume

def sqCost (B : IntervalBackground) := 2*gronwall B^2

structure Rows (r : Coordinates.Range) (B : IntervalBackground) (A C : ℝ)
    (y : State n) (P : GroupSystem n) : Prop where
  full : ∀ i, bulkTrueBounds P B.T i C
  ranges : ∀ i j, i ≠ j → ∀ t ∈ Icc 0 P.t₁, Ranges P B.toVlasovBackground A r.β i j t
  sup : ∀ i, ∀ t ∈ Icc 0 B.T, atTime B y i t ≤ error B y i
  sq : ∀ i, error B y i ^ 2 ≤ sqCost B * (Restoration.R (2*r.γ) n ^ 2 +
    traceFee r B A * (Real.log n / n) * row P B A i)


theorem rows (r : Coordinates.Range) (B : IntervalBackground) (u : Passages.Graph.Settings) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (y : State n) (P : GroupSystem n),
      IsOrbit B y B.T P →
      Passages.Graph.Start B.toVlasovBackground r r.c u.ψ (trial B n) y →
      Passages.Graph.Physical r B.toVlasovBackground u P → Rows r B u.A C y P := by
  let A := u.A
  have ap := u.ap
  obtain ⟨c,C,cp,Cp,n₀,ok⟩ := proposition_bulk_proof.{0} B.toVlasovBackground r.β r.γ
    r.hβ r.hβγ r.hγ r.C r.hC A ap r.c r.hc
  refine ⟨C,Cp,?_⟩
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3,
    Restoration.bulk_middle (show r.γ < 2*r.γ by linarith [r.hβ,r.hβγ]) cp] with
      n hn n3 m y P h x g
  have sys : IsPhysicalSystem B.toVlasovBackground (trial B n) y B.T P := h
  obtain ⟨co,groups,rem,all⟩ := ok n hn (trial B n) y B.T P sys x.state x.sep x.probe g.tree g.arms
  have a := isBulkAdmissible_bulkStrongNeighbors _ r.β r.hβ co
  have lg : 0 < probeLog n := zero_lt_one.trans
    (one_lt_log_of_three_le (show (3:ℝ) ≤ n by exact_mod_cast n3))
  have b (i : Fin n) := by
    have d (t : ℝ) (ht : t ∈ Icc 0 B.T) :
        (∑ j ∈ strong r B A P i, P.I_int i j (Icc 0 t)) ≤ impulse r B A P i := by
      refine Finset.sum_le_sum fun j hj => ?_
      have u := (localPair_trace_of_bulk sys n3 ap groups
        (adj_strong.mp hj).1 (by rwa [h.finish] : t ∈ Icc 0 P.t₁)).2
      rw [sys.2.2.2.2.1] at u
      exact u
    exact error_bound (by_impulse h i (a i).1 n3 (by positivity : 0 ≤ c*probeLog n*Real.sqrt (probeH n))
      (impulse_nn r B A P i) (show 0 ≤ Restoration.R (2*r.γ) n by unfold Restoration.R; positivity)
      (fun t ht => rem i _ (a i) t ht.1 ht.2) (fun t ht => m t (ht.2.trans B.hT_le_one)) d)
  refine ⟨all,fun _ _ ne _ ht => embed_pair sys n3 ap groups ne ht,fun i => (b i).1,fun i => ?_⟩
  have u := b i
  have ep := (atTime_nn B y i 0).trans (u.1 0 ⟨le_rfl,B.hT.le⟩)
  apply (pow_le_pow_left₀ ep u.2 2).trans
  rw [mul_pow]
  unfold sqCost
  have j := impulse_sq h n3 ap i (r:=r) (a i).2.2
  generalize Restoration.R (2*r.γ) n = L
  rw [mul_assoc, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [j,sq_nonneg (L-impulse r B A P i)]

end
end CoulombR12.Strong
