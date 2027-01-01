import CoulombR12.VelocityPath.Trace
import CoulombR12.Binned.Payment

/-! A uniform bound on the full integrated forcing error at every vertex whose incident physical weights are bounded. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityPath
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
open SimpleGraph Binned
open VelocityTest (radExp Row)
open Restoration (R Rp single one_cont edgeX)
open Restore (Actual unpaid)
variable {e f : LocalEdge B} {Q h η : ℝ} {J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

def Controlled (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings) (ρ : ℝ)
    (B : GroupSystem n) :=
  ∀ (i : Fin n) (M : ℝ), 0 ≤ M →
    (∀ j, i ≠ j → bulkWeight B T A.A i j ≤ (n:ℝ)^M) →
    ∀ t ∈ Icc 0 B.t₁, ‖unpaid F.base B i t‖ ≤ charge w * (n:ℝ)^radExp M ρ

theorem bound (F : FlowData a T) (w : Coordinates.Range)
    (A : Graph.Settings) (small : w.γ < ρ/2) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {w₀ : Targets} {D Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F w A D Z Λ w₀ hn hc x →
      Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
      w.δ' ≤ w.p.deltaStar → Graph.Terminal w D Z n → Controlled F w A ρ B := by
  have rp : 0 < ρ := by linarith only [w.hβ,w.hβγ,small]
  obtain ⟨c,C,cp,_,n₀,ok⟩ := proposition_bulk_proof.{0} F.base w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A.A A.ap w.c w.hc
  filter_upwards [eventually_ge_atTop n₀,Restoration.bulk_middle small cp,
    trace rp (bulkTraceConst_pos F.base w.β) A.ap] with n h₀ m b B w₀ D Z Λ hn hc x h l δ term i χ p q t ht
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := h.orbit
  have data := (h.endpoint δ term).2.2
  obtain ⟨co,groups,rem,_⟩ := ok _ h₀ (trial F.extended n) x.val B.t₁ B sys l.state l.sep l.probe
    data.tree data.arms
  have a := isBulkAdmissible_bulkStrongNeighbors _ w.β w.hβ co i
  let J := Primitive.near w A T B i
  have n₃ : (3:ℝ) ≤ n := by exact_mod_cast hn
  have nn : (1:ℝ) ≤ n := by linarith
  have y : Icc 0 B.t₁ ⊆ Icc 0 T := Icc_subset_Icc le_rfl h.orbit.2.1
  have z : 0 ≤ (n:ℝ)^radExp χ ρ := by positivity
  have g (u : ℝ) (hu : u ∈ Icc 0 B.t₁) :
      ‖∫ r in (0:ℝ)..u, ∑ j ∈ J, bulkPairForce B i j r‖ ≤
        2*(bulkK0 w.β:ℝ) * (n:ℝ)^radExp χ ρ := by
    have card : (J.card:ℝ) ≤ 2*(bulkK0 w.β:ℝ) := by exact_mod_cast a.2.2.le
    refine (norm_integral_bulkPairForce_sum_le sys i J a.1 hu.1 hu.2).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((n:ℝ)^radExp χ ρ) fun j hj => ?_).trans ?_
    · have ne := (Primitive.mem_near.mp hj).1
      have s := (localPair_trace_of_bulk sys hn A.ap groups ne hu).2
      rw [h.setup.size] at s
      exact s.trans (b χ _ (q j ne))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card z
  have a₁ := (rem i _ a t ht.1 ht.2).trans ((m t ((y ht).2.trans F.hT)).trans (base nn p))
  rw [decompose (physical h) (I:=J) a.1 ht,charge,add_mul,one_mul]
  exact (norm_add_le ..).trans (add_le_add a₁ (g _ ht))

end
end CoulombR12.VelocityPath
