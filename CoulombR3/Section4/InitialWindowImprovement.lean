import CoulombR3.Section4.InitialWindowClosed
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


def Improved (I : Initial) (P : ClassicalDensity T) (t : ℝ) :=
  (∀ z, P.f t z ≠ 0 → ‖z.2‖ ≤ speed I+1/2) ∧
  ∀ z, dn (P.phaseD t z) ≤ Real.sqrt 2 * grad I

lemma improvement (P : ClassicalDensity T) (ht : t ∈ Icc 0 T)
    (hi : P.f 0 = I.p) (tw : t ≤ T₀ I) (h : ∀ s ∈ Icc 0 t, Trial I P s) :
    Improved I P t := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have o : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  constructor
  · intro z hz
    rw [from_initial P ht hi] at hz
    have e := speed_step P ht o z (M:=force I) (by
      rw [uIcc_of_ge ht.1]
      exact fun r hr => force_bound (sub hr) hi (h _ hr))
    rw [zero_sub,abs_neg,abs_of_nonneg ht.1] at e
    exact e.trans (add_le_add (speed_bound hz) (inc tw))
  · intro z
    have p := grad_pos I
    have a := slope_growth P ht hi
      (H:=slope I) (fun r hr => slope_bound (sub hr) hi (h _ hr))
    exact (grad_of_slope (L₀:=P.phaseD t) (P.phaseDeriv _ ht z) (by positivity) a).trans
      (improve tw)

lemma support_right (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (h : Improved I P t) :
    ∀ᶠ s in 𝓝 t, s ∈ Icc 0 T → ∀ z, P.f s z ≠ 0 → ‖z.2‖ ≤ speed I+1 := by
  have a : Continuous (fun s => P.M*|t-s|) := by fun_prop
  have b : ∀ᶠ s in 𝓝 t, P.M*|t-s| < 1/2 :=
    a.continuousAt.eventually (gt_mem_nhds (by norm_num : P.M * |t-t| < 1/2))
  filter_upwards [b] with s e hs z ne
  have q := speed_step P hs ht z (M:=P.M)
    (fun r hr => P.be _ (uIcc_subset_Icc hs ht hr))
  have f := h.1 ((trajectories P hs).atPhase z t) (by rwa [along P hs z ht])
  linarith

end
end CoulombR3.Section4.InitialWindow
