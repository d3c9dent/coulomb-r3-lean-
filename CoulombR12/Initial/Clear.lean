import CoulombR12.Initial.Adjacent

/-! The five extra pair tests cannot occur at zero, including a tie.
The statement holds simultaneously for all prefixes of every orbit
with a sample from the same high-probability event. -/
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

open Passages.Individual
variable {P : GroupSystem n} {e f : LocalEdge P} {r₀ : Graph.Settings}


theorem launch_of_orbit (h : Strong.IsOrbit F.extended y s P)
    (hn : 3 ≤ n) (reg : regular F.extended y)
    (a : lone F r₀.ψ r₀.A y) (b : own F r₀.ψ r₀.A y) : Launch F r₀ P := by
  have p : P.N = n := h.2.2.2.2.1
  have q : Start.snap P = y := h.input
  exact ⟨p,⟨h.2.2.1,by rw [p];exact_mod_cast hn⟩,
    by rw [q]; exact reg,by rw [q]; exact a,by rw [q];exact b⟩

theorem Launch.no_hit (H : Launch F r₀ P) (Λ : Finset ℝ) (e : LocalEdge P) :
    ¬occurs (background F) r₀.Tbar r₀.A r₀.ψ r₀.ε Λ e 0 := by
  have z := secondary_zero H.setup e (cell_spec (background F).hT (background F).hL0).1
  have p := P.hN
  rintro (⟨tag,u|⟨ν,_,_,x⟩⟩|⟨_,_,⟨_,g⟩|g|⟨_,g⟩⟩)
  · exact H.small_mark tag u
  · rw [z] at x; exact (Real.rpow_pos_of_pos p _).not_ge x
  · rw [z] at g; exact (Real.rpow_pos_of_pos p _).not_ge g
  · rw [z,mul_zero] at g; exact (Real.rpow_pos_of_pos p _).not_ge g
  · rw [z,mul_zero] at g; exact (Real.rpow_pos_of_pos p _).not_ge g

theorem launch_law (F : FlowData a T) (u : Graph.Settings) (p : fineMark u.ψ)
    (h : returnCondition W F.toDensity) (S : Threshold W (law F.extended)) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) (U : ℕ → Set PhasePoint)
    (r : ∀ᶠ n in atTop, Region F S c n (U n))
    (good : High F.extended (fun n y => ∀ i, y i ∈ U n)) :
    High F.extended (fun n y =>
      ∀ (P : GroupSystem n) (s : ℝ), Strong.IsOrbit F.extended y s P → Launch F u P) := by
  refine ((regular_high F.extended).both ((isolated F p u.ap h S cp buf U r good).both
    (own_law F p u.ap h S cp buf))).mono ?_
  filter_upwards [eventually_ge_atTop 3] with n k y v P s o
  exact launch_of_orbit o k v.1 v.2.1 v.2.2
end
end CoulombR12.Initial
