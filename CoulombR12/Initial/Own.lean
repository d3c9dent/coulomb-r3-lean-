import CoulombR12.Initial.ZeroVisit

/-! Neither type of initial mark can have a large Q times physical
mass once the narrow-visit event has been excluded. -/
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

theorem zero_cost (B : IntervalBackground) (hn : regular B y) (i j : Fin n) (A : ℝ) :
    Start.W (original B) n A y s(i,j) =
      (A*Real.log n)⁻¹ * (n * ‖(y i).1-(y j).1‖^2 * speed n (y i) (y j)^2)⁻¹ := by
  have u : Start.Regular (original B) y := hn
  rw [Start.W,Start.pairs_eq,Start.weight,Start.energy,indicator_of_mem
    (Start.difference (u.1 i) (u.1 j)),Start.Y]
  change (A * ‖(y i).1-(y j).1‖^2 * speed n (y i) (y j)^2)⁻¹ / _ = _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def own (F : FlowData a T) (ψ A : ℝ) (y : State n) :=
  ∀ i j, i ≠ j → mark (background F) n ψ (y i) (y j) →
    speed n (y i) (y j) * Start.W (original F.extended) n A y s(i,j) < (n:ℝ)^(100*ψ)

theorem own_check (F : FlowData a T) (p : fineMark ψ)
    (l : 1 < (n:ℝ)) (v : 1 ≤ A*Real.log n) (reg : regular F.extended y)
    (u : ∀ i, y i ∈ K)
    (b : ∀ i j, i ≠ j → (y i,y j) ∉ narrow F n ψ K) : own F ψ A y := by
  intro i j d m
  have np := zero_lt_one.trans l
  have rp : 0 < ‖(y i).1-(y j).1‖ := norm_sub_pos_iff.mpr (reg.2.ne d)
  have qp : 0 < speed n (y i) (y j) :=
    (Real.rpow_pos_of_pos np _).trans_le (Start.floor_scale l.le rp (norm_nonneg _))
  rw [zero_cost F.extended reg]
  apply lt_of_not_ge
  intro h
  have t := too_close np qp rp v h
  rcases le_or_gt (speed n (y i) (y j)) (cutoff n ψ) with a|a
  · exact t.not_gt (slow_apart l p rp (norm_nonneg _) a)
  · exact b i j d ⟨⟨u i,u j,a,m⟩,t⟩

theorem own_law (F : FlowData a T) (p : fineMark ψ) (ap : 0 < A)
    (h : returnCondition W F.toDensity) (S : Threshold W (law F.extended)) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) :
    High F.extended (fun _ => own F ψ A) := by
  refine ((regular_high F.extended).both ((all_inner F S).both (first_law F p.1 h S cp buf))).mono ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1/A))] with n l e y u
  exact own_check F p (by exact_mod_cast l) (by rw [mul_comm]; exact (div_le_iff₀ ap).mp e)
    u.1 u.2.1 u.2.2
end
end CoulombR12.Initial
