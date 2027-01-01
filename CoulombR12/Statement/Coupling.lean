import CoulombR12.Statement.Equivalence

/-! Delivery of estimates for the flow of the supplied solution itself. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Statement
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Background Picard Returns
open scoped Interval RealInnerProductSpace
variable {T R d k r : ℝ}

open Particles
open CoulombR3.Section4.Main (RatesOn OnEvent SolvesA meanSquare energyErrors W₂ variation
  iid motion marginalLaw MomentLimit PathLimit peakLoss reference coupled uniformError pathDistance
  probability_of_mass forward)
variable {n j : ℕ} {f₀ : PhasePoint → ℝ} {f g : ℝ → PhasePoint → ℝ}
    {Φ Ψ : ℝ → PhasePoint → PhasePoint} {ε p : ℝ}

/-- The limiting path starts at time zero. Constant extensions outside
[0,T] are used solely to work with continuous maps on all of ℝ. -/
def coupledFlow (Q : Tower.First T) (t : ℝ) := phase Q 0 (max 0 (min T t))

theorem coupled_eq (Q : Tower.First T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    coupledFlow Q t = phase Q 0 t := by
  rw [coupledFlow,min_eq_right ht.2,max_eq_right ht.1]

theorem coupled_cont (Q : Tower.First T) (P : Density T) (e : P.f = Q.f) (tn : 0 ≤ T) :
    Continuous (uncurry (coupledFlow Q)) := by
  have h : uncurry (coupledFlow Q) =
      fun p : ℝ × PhasePoint => P.move 0 (max 0 (min T p.1)) p.2 := by
    funext p
    exact congrFun (phase_eq Q P e (left_mem_Icc.mpr tn) (Density.clip tn p.1).property) p.2
  rw [h]
  exact P.move_cont continuous_const (continuous_const.max (continuous_const.min continuous_fst))
    continuous_snd

theorem rates_congr (e : ∀ t ∈ Icc 0 T, Φ t = Ψ t)
    (h : RatesOn f₀ f Φ T ε) : RatesOn f₀ f Ψ T ε := by
  obtain ⟨d,c,C,dp,cp,Cp,b,v⟩ := h
  refine ⟨d,c,C,dp,cp,Cp,?_,v⟩
  intro n np
  obtain ⟨H,m,l,g⟩ := b n np
  refine ⟨H,m,l,?_⟩
  intro x hx
  have a := g x hx
  refine ⟨a.solution,?_,a.wasserstein,a.speeds,a.separation,a.energy,a.energy_at⟩
  apply le_trans _ a.trajectory
  apply le_of_eq
  unfold meanSquare
  congr 1
  refine Finset.sum_congr rfl fun i _ => CoulombR3.Section4.Main.same_sup ?_
  intro t ht
  rw [e _ ht]

theorem paths_congr (e : ∀ t ∈ Icc 0 T, Φ t = Ψ t)
    (a : Continuous (uncurry Φ)) (b : Continuous (uncurry Ψ))
    (h : PathLimit f₀ a T j) : PathLimit f₀ b T j := by
  have u : reference a T = reference b T := by
    funext z
    apply ContinuousMap.ext
    intro t
    exact congrFun (e _ t.property) z
  have uc (n : ℕ) (kn : j ≤ n) : coupled a T kn = coupled b T kn := by
    unfold coupled
    rw [u]
  have v (n : ℕ) (kn : j ≤ n) : uniformError a T kn = uniformError b T kn := by
    unfold uniformError
    rw [uc]
  constructor
  · intro n kn
    simpa only [uc,u] using h.product kn
  · intro n kn
    rw [← v]
    exact h.measurable kn
  intro δ dp η ep
  filter_upwards [h.convergence δ dp η ep] with n hn
  intro kn
  rw [← v]
  exact hn kn

end
end CoulombR12.Statement
