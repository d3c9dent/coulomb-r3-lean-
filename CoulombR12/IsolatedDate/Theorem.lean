import CoulombR12.IsolatedDate.Budget

/-! One isolated time, with the signed extension and uniformity on the actual occupied sets. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : ℝ}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}
open Returns (Threshold Weights Buffered returnCondition)
open Returns.Chart (Dates Twin)
open ShortPath (integral ratio propagated coefficient)
variable {α β γ ξ η δ κ σ A N R W₁ : ℝ} {K : Set PhasePoint}
  {f : ℝ → ℝ≥0∞} {W : Weights} {μ : Measure PhasePoint} {S₀ : Threshold W μ}
  {z₀ : Twin} {e : Dates} {Δ : V → ℝ}

variable [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
lemma Estimate.bound (h : Estimate F K C d D r Q p q A P U H)
    {f : Input V → ℝ≥0∞}
    (admit : ∀ w, f w ≠ 0 → Admits F K C d D r Q p q A P U w (f w)) :
    (∫⁻ w, f w) ≤ ENNReal.ofReal H := by
  obtain ⟨g,_,a,c⟩ := h
  refine (lintegral_mono (g:=g) fun w => ?_).trans c
  by_cases z : f w = 0
  · exact z.le.trans bot_le
  exact a _ _ (admit w z)

/-- Uniform bound for arbitrary compact buffered sets. Even the cut
on the isolated radius and the upper cut on the endpoint error can be dropped. -/
theorem buffered (F : FlowData a T) (h : returnCondition W F.toDensity)
    (S : Threshold W μ) (R : ℝ) (hd : 0 < d) (small : a ≤ d/4)
    (cp : 1 ≤ C) (pb : 0 < B) (pe : 0 < η) (pk : 0 < κ)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    ∃ D H : ℝ, 0 < D ∧ 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∀ K ⊆ closedBall (0:PhasePoint) R, IsCompact K → Buffered S κ n K →
      ∀ (r Q p q b A : ℝ) (P U : V → ℝ), Bounds C r Q p q b A P U →
        (n:ℝ)^(-B) ≤ b →
        Estimate F K C d D r Q p q A P U (H*(n:ℝ)^η*(1+A^3/(Q*b^2))) := by
  obtain ⟨D,room⟩ := ShortFlow.exists_room F cp (Fintype.card V)
  obtain ⟨M,m⟩ := wide F cp (Fintype.card V)
  refine ⟨D,constant M C R (Fintype.card V),room.dp,constant_pos M R _ cp,?_⟩
  filter_upwards [OccupiedCycle.parallel F h S R hd small m.mp pb pe pk,
    eventually_ge_atTop (1:ℕ)] with n pay nn K sub ck buf r Q p q b A P U s low
  have y : PairPrice F K M d b ((n:ℝ)^η) :=
    fun r Q L q rp cap qp lp bl up => pay K sub ck buf r Q L q rp cap qp lp (low.trans bl) up
  exact estimate m room ck.measurableSet sub y (Real.one_le_rpow (by exact_mod_cast nn) pe.le) s

/-- Lemma cycle:isolated and equation cycle:nearstar. The small signed-time
extension, one polynomial scale exponent and an arbitrarily small loss are fixed
before the uniform choice of scales, gap times, charged configurations or
endpoint prescriptions. The first two enlarged layers and the base layer are
handled simultaneously. -/
theorem lemma_isolated (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (h : returnCondition W F.toDensity) (hd : 0 < d) (small : a ≤ d/4)
    (cp : 1 ≤ C) (pb : 0 < B) (pe : 0 < η)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    ∃ κ D H : ℝ, 0 < κ ∧ 0 < D ∧ 0 < H ∧ OccupiedCycle.valid F S κ ∧
      ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ 2 →
      ∀ (r Q p q b A : ℝ) (P U : V → ℝ), Bounds C r Q p q b A P U →
        (n:ℝ)^(-B) ≤ b →
        Estimate F (Comparison.region F S κ n j) C d D r Q p q A P U
          (H*(n:ℝ)^η*(1+A^3/(Q*b^2))) := by
  obtain ⟨κ,kp,hk⟩ := OccupiedCycle.layers F S
  obtain ⟨D,H,dp,hp,pay⟩ := buffered F h S (Comparison.bound F κ) hd small cp pb pe kp V
  refine ⟨κ,D,H,kp,dp,hp,hk,?_⟩
  filter_upwards [pay] with n g j l
  have ck := S.compact_layer (Initial.initial_compact F) n κ j
  exact g _ (fun x u => mem_closedBall_zero_iff.mpr
    ((Comparison.range F S kp n j (by omega)).bound x u)) ck (hk n j l)

end
end CoulombR12.IsolatedDate
