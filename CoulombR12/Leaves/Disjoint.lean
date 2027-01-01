import CoulombR12.Leaves.Triples
import CoulombR12.Leaves.Charges

/-! Each marked edge is isolated from all other marked and all
distinct heavy physical edges. No restriction on its own weight. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}


def lone (F : FlowData a T) (ψ A : ℝ) (y : State n) :=
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l → mark (background F) n ψ (y i) (y j) →
    ¬ mark (background F) n ψ (y i) (y l) ∧
    ¬ Start.high (original F.extended) n A Start.heavy y i l

theorem overlap (m : MeasurableSet J) (p : paid F n ψ J) (ap : 0 < A)
    (nl : 1 < (n:ℝ)) (l : 1 ≤ Real.log (n:ℝ)) :
    {y : State n | (∀ i, y i ∈ J) ∧ ¬lone F ψ A y} ⊆
      crowded (ticket F n ψ J) (eitherEdge m p ap nl.le l).f n := by
  rintro y ⟨x,q⟩
  unfold lone at q
  push Not at q
  obtain ⟨i,j,k,d,g,f,r,s⟩ := q
  refine ⟨i,j,k,d,g,f,⟨x j,x i,(flip_mark ..).mp r⟩,heavy_charge m p ap nl l ?_⟩
  by_cases b : mark (background F) n ψ (y i) (y k)
  · exact Or.inl ⟨x k,x i,(flip_mark ..).mp b⟩
  · exact Or.inr (s b)

theorem isolated (F : FlowData a T) (p : fineMark ψ) (ap : 0 < A)
    (h : returnCondition W F.toDensity) (S : Threshold W (law F.extended)) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) (U : ℕ → Set PhasePoint)
    (r : ∀ᶠ n in atTop, Region F S c n (U n))
    (good : High F.extended (fun n y => ∀ i, y i ∈ U n)) :
    High F.extended (fun _ => lone F ψ A) := by
  have a : High F.extended (fun n y => (∀ i, y i ∈ U n) → lone F ψ A y) := by
    refine ⟨2,ud-61*ψ,by norm_num,by linarith [p.1,p.2],?_⟩
    filter_upwards [r,enough_log,eventually_gt_atTop (1:ℕ),net F p S c,heavy_net F.extended ap,
      unconditional F p h S cp buf] with n k l t fee y z
    have nl : 1 < (n:ℝ) := by exact_mod_cast t
    have np := zero_lt_one.trans nl
    have v : paid F n ψ (U n) := fee k
    simp only [not_imp]
    refine (measure_mono (overlap k.meas v ap nl l)).trans
      ((crowded_bound (eitherEdge k.meas v ap nl.le l) (ticket_meas F n ψ k.meas) n).trans ?_)
    rw [← three_power np]
    apply mul_le_mul_right
    refine mul_le_mul (add_le_add le_rfl (ENNReal.ofReal_le_ofReal y)) ?_ bot_le bot_le
    exact (ofReal_measureReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (z k.sub))
  exact (good.both a).mono (Eventually.of_forall fun _ _ u => u.2 u.1)
end
end CoulombR12.Initial
