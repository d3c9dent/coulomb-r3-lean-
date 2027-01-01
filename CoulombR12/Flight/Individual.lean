import CoulombR12.Flight.Scale

/-! Control of a single orbit by its largest incident bulk weight. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Flight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

def Light (B : GroupSystem n) (T : ℝ) (A : Graph.Settings) (i : Fin n) (χ : ℝ) :=
  ∀ j, i ≠ j → bulkWeight B T A.A i j ≤ (n:ℝ)^χ

def fee (F : FlowData a T) (w : Coordinates.Range) :=
  (1 + F.base.L0 * Real.exp F.base.L0) * (1 + 2*(bulkK0 w.β:ℝ))

lemma fee_pos (F : FlowData a T) (w : Coordinates.Range) : 0 < fee F w := by
  have := F.base.hL0
  unfold fee;positivity

theorem individual (F : FlowData a T) (w : Coordinates.Range)
    (A : Graph.Settings) (small : w.γ < precision) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {w₀ : Targets} {D Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F w A D Z Λ w₀ hn hc x →
      Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
      w.δ' ≤ w.p.deltaStar → Graph.Terminal w D Z n → ∀ i χ, 0 ≤ χ → Light B T A i χ →
      ∀ t ∈ Icc 0 B.t₁, dist (LaunchTest.actual F.origin.2 i x t)
        (LaunchTest.ordinary F.toDensity (x.val i) t) ≤ fee F w * scale n χ := by
  obtain ⟨c,C,cp,_,n₀,ok⟩ := proposition_bulk_proof.{0} F.base w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A.A A.ap w.c w.hc
  filter_upwards [eventually_ge_atTop n₀,Restoration.bulk_middle small cp,
    trace (bulkTraceConst_pos F.base w.β) A.ap] with n h₀ m b B w₀ D Z Λ hn hc x h l δ term i χ p q t ht
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := h.orbit
  have data := (h.endpoint δ term).2.2
  obtain ⟨co,groups,rem,_⟩ := ok _ h₀ (trial F.extended n) x.val B.t₁ B sys l.state l.sep l.probe
    data.tree data.arms
  have a := isBulkAdmissible_bulkStrongNeighbors _ w.β w.hβ co i
  let J := Primitive.near w A T B i
  have n₃ : (3:ℝ) ≤ n := by exact_mod_cast hn
  have nn : (1:ℝ) ≤ n := by linarith
  have lg : 0 < probeLog n := zero_lt_one.trans (one_lt_log_of_three_le n₃)
  have y : Icc 0 B.t₁ ⊆ Icc 0 T := Icc_subset_Icc le_rfl h.orbit.2.1
  have z : 0 ≤ scale n χ := scale_nn n _
  have g (u : ℝ) (hu : u ∈ Icc 0 B.t₁) :
      ‖∫ r in (0:ℝ)..u, ∑ j ∈ J, bulkPairForce B i j r‖ ≤
        2*(bulkK0 w.β:ℝ) * scale n χ := by
    have card : (J.card:ℝ) ≤ 2*(bulkK0 w.β:ℝ) := by exact_mod_cast a.2.2.le
    refine (norm_integral_bulkPairForce_sum_le sys i J a.1 hu.1 hu.2).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (scale n χ) fun j hj => ?_).trans ?_
    · have ne := (Primitive.mem_near.mp hj).1
      have s := (localPair_trace_of_bulk sys hn A.ap groups ne hu).2
      rw [h.setup.size] at s
      exact s.trans (b χ _ (q j ne))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card z
  have s : 0 ≤ c*probeLog n*Real.sqrt (probeH n) := by positivity
  have d := bulk_shift_bound_of_remainder_and_impulse sys i J a.1 (by omega) h.pos.le le_rfl
    (sys.2.1.trans F.hT) s (by positivity) (fun u hu => rem i _ a u hu.1 hu.2) g t ht
  have e : run x.val t = history B t := by
    rw [h.orbit.physical.realized ht,h.orbit.input]
  rw [LaunchTest.actual_apply _ _ _ (y ht),e,dist_eq_norm,LaunchTest.ordinary]
  change ‖B.x i t - (F.toDensity.move 0 t (x.val i)).1‖ ≤ _
  rw [←Initial.reference F (y ht)]
  have mh : probeH n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (one_lt_log_of_three_le n₃).le (by norm_num)
  have l₁ := F.base.hL0
  refine d.trans ?_
  rw [fee,mul_assoc _ (1 + 2*(bulkK0 w.β:ℝ)) (scale n χ),add_mul (1:ℝ) _ (scale n χ),one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (show 0 ≤ 1+F.base.L0*Real.exp F.base.L0 by positivity)
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right s mh)
    (show 0 ≤ bulkRho n w.γ t by unfold bulkRho;positivity)).trans
    ((m t ((y ht).2.trans F.hT)).trans (start nn p))

end
end CoulombR12.Flight
