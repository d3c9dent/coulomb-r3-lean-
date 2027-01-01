import CoulombR12.Statement.AtZero

/-! Bounds at time zero and measurability of the energy and transport loss. -/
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

theorem sup_zero (F : ℝ → ℝ) : bulkSupOn F 0 = F 0 := by
  simp [bulkSupOn]

theorem zero_rates (prob : IsProbabilityMeasure (phaseDensity f₀))
    (ef : f 0 = f₀) (eg : g 0 = f₀) (e : ∀ z, Φ 0 z = z)
    (tn : 0 ≤ T) (h : RatesOn f₀ g Ψ T ε) : RatesOn f₀ f Φ 0 ε := by
  obtain ⟨d,c,C,dp,cp,Cp,b,_⟩ := h
  have hz := left_mem_Icc.mpr tn
  have eq := ef.trans eg.symm
  refine ⟨d,c,C,dp,cp,Cp,?_,?_⟩
  · intro n np
    obtain ⟨H,m,l,u⟩ := b n np
    refine ⟨H,m,l,?_⟩
    intro x hx
    have a := u x hx
    have he : energyErrors f x 0 ≤ (n:ℝ) ^ (-(1/2:ℝ)+ε) := by
      simpa only [energyErrors,eq] using a.energy_at _ hz
    refine ⟨a.solution,?_,?_,fun t ht => a.speeds t (Icc_subset_Icc_right tn ht),
      fun t ht => a.separation t (Icc_subset_Icc_right tn ht),?_,?_⟩
    · simp only [meanSquare,sup_zero,a.solution.start,e,sub_self,norm_zero,
        add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,zero_div]
      positivity
    · intro t ht
      have ht' : t = 0 := le_antisymm ht.2 ht.1
      subst t
      simpa only [W₂,eq] using a.wasserstein _ hz
    · rwa [sup_zero]
    intro t ht
    rwa [show t = 0 from le_antisymm ht.2 ht.1]
  intro n j jp kn
  rw [sup_zero]
  exact (variation_zero prob ef (jp.trans kn) kn).trans (by positivity)

theorem peak_zero (f : ℝ → PhasePoint → ℝ) (x : State n) :
    peakLoss f 0 x = W₂ f x 0 ^ 2 + energyErrors f x 0 := sup_zero _

theorem peak_zero_meas {a : ℝ} (G : FlowData a T) (eg : G.f 0 = f₀)
    (ef : f 0 = f₀) (np : 0 < n) : AEMeasurable (peakLoss f 0) (iid f₀ n) := by
  let _ : NeZero n := ⟨np.ne'⟩
  have h := ofFlow_valid G G.toDensity rfl rfl
  have u : (peakLoss f 0 : State n → ℝ) = fun x => Energy.combinedError G.extended x 0 := by
    funext x
    rw [peak_zero,Main.combined_eq h np x G.origin]
    simp only [W₂,energyErrors,ef,eg]
  rw [u,←Main.sample_eq h G.origin.2 eg n]
  change AEMeasurable _ (samples G.extended (Fin n))
  rw [←Measure.restrict_eq_self_of_ae_mem (Energy.in_region G.extended n)]
  apply aemeasurable_restrict_of_measurable_subtype (Energy.region_meas _ _)
  exact (Energy.combined_cont (n:=n) G.extended (by exact_mod_cast np) G.origin).measurable

end
end CoulombR12.Statement
