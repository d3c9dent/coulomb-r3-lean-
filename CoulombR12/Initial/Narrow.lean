import CoulombR12.Initial.Two

/-! Forecast marks with a narrow visit at zero. The second visit can
always be chosen at lag at least half the forecast separation. -/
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

def narrow (F : FlowData a T) (N ψ : ℝ) (K : Set PhasePoint) :=
  {z ∈ forecast F N ψ K | ‖z.1.1-z.2.1‖ ≤ wide N (-50*ψ) (speed N z.1 z.2)}

def firstSlice (F : FlowData a T) (N ψ : ℝ) (K : Set PhasePoint) (Q : ℝ) :=
  {z ∈ narrow F N ψ K | Q ≤ speed N z.1 z.2 ∧ speed N z.1 z.2 < 2*Q}

theorem first_cover (F : FlowData a T) (K : Set PhasePoint) (n : 1 ≤ N) (p : 0 < ψ) :
    narrow F N ψ K ⊆ ⋃ i ∈ bins N ψ, firstSlice F N ψ K (dyad (cutoff N ψ) i) := by
  intro z h
  obtain ⟨i,l,r⟩ := mem_iUnion₂.mp (dyadic_cover F K n p h.1)
  exact mem_iUnion₂.mpr ⟨i,l,h,r.2⟩

theorem narrow_sliced (n : 0 < N) (q : 0 < Q) (rh : 1 ≤ R) (k : K ⊆ closedBall 0 R) :
    firstSlice F N ψ K Q ⊆ Chart.visitsTwo F.toDensity 0 K (lag F/2)
      (wide N (-50*ψ) Q) (wide N ψ Q) (4*R*Q) := by
  rintro z ⟨⟨⟨x,y,p,h⟩,a⟩,l,u⟩
  have d := distance rh (k x) (k y) u
  refine ⟨x,y,⟨0,F.origin,?_⟩,0,F.origin,?_⟩
  · rw [Force.zero_go,F.toDensity.move_self F.origin,F.toDensity.move_self F.origin]
    exact d
  have r : Chart.gap F.toDensity 0 0 z 0 ≤ wide N (-50*ψ) Q := by
    rw [Chart.gap,Force.zero_go,F.toDensity.move_self F.origin,F.toDensity.move_self F.origin,
      dist_eq_norm]
    exact a.trans (wide_flip n q l _)
  obtain ⟨_,_,t,s,ht,hs,g⟩ := Or.resolve_left h p.not_ge
  change lag F ≤ |t-s| at g
  rcases le_total (lag F/2) |t-0| with e|e
  · exact ⟨t,ht.1,e,r,measured ht n q l⟩
  · refine ⟨s,hs.1,?_,r,measured hs n q l⟩
    rw [sub_zero] at e ⊢
    linarith [abs_sub t s]

theorem narrow_four (n : 0 < N) (qp : 0 < Q) (ψ η R : ℝ) :
    N^η * (4*R*Q)^2 * wide N (-50*ψ) Q ^ 2 * wide N ψ Q ^ 2 =
      (4*R)^2 * N^(-2-98*ψ+η) := by
  rw [wide_sq n qp,wide_sq n qp,
    show -2-98*ψ+η = η+(-1+2*(-50*ψ))+(-1+2*ψ) by ring,
    Real.rpow_add n (η+(-1+2*(-50*ψ))) _,Real.rpow_add n η _]
  field_simp
end
end CoulombR12.Initial
