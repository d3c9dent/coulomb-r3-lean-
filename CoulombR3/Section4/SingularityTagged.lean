import CoulombR3.Section4.SingularityConditional
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Singularity
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard InitialWindow Metric Warm Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {x₀ y₀ p₀ q₀ u₀ v₀ : R3} {i j' : Fin n}
  {γ : ℝ} {M : ℝ} {ρ : Measure PhasePoint}


def acceleration (i : Fin n) (x : State n) := (Particles.rhs x i).2

lemma acceleration_m (i : Fin n) : Measurable (acceleration i) := by
  change Measurable (fun x : State n => (n:ℝ)⁻¹ • ∑ j, coulombK (diff x i j))
  refine (measurable_const (a:=(n:ℝ)⁻¹)).smul (Finset.measurable_sum _ ?_)
  intro j _
  exact measurable_coulombK.comp ((measurable_pi_apply i).fst.sub (measurable_pi_apply j).fst)

lemma isolate (i : Fin n) (x : State n) (z : PhasePoint) :
    acceleration i.succ (Averages.insert n PhasePoint (z,x)) =
      forceAt ((n+1:ℕ):ℝ) (x i).1 (∑ j, coulombK (diff x i j)) z := by
  unfold acceleration Particles.rhs
  dsimp only
  rw [Fin.sum_univ_succ]
  simp only [forceAt,diff,insert_succ,insert_zero]

lemma tagged_succ (I : Initial) (i : Fin n) :
    ¬ MemLp (acceleration i.succ) 2 (copies (phaseDensity I.p) (n+1)) := by
  have := I.prob
  intro h
  have j := h.comp_measurePreserving (insert_law (phaseDensity I.p) n)
  have a := (memLp_two_iff_integrable_sq_norm j.aestronglyMeasurable).mp j
  have e := (measurePreserving_eval (fun _ : Fin n => phaseDensity I.p) i).quasiMeasurePreserving.ae
    (occupied_ae I)
  obtain ⟨x,c,p⟩ := (a.prod_left_ae.and e).exists
  simp only [comp_apply,isolate] at c
  exact conditional_not_L2 (I:=I) (x₀:=(x i).1) p (∑ j, coulombK (diff x i j))
    (show 0 < ((n+1:ℕ):ℝ) by positivity)
    ((memLp_two_iff_integrable_sq_norm (force_meas _ _ _).aestronglyMeasurable).mpr c)

lemma tagged (I : Initial) (hn : 2 ≤ n) (i : Fin n) :
    ¬ MemLp (acceleration i) 2 (copies (phaseDensity I.p) n) := by
  cases n with
  | zero => omega
  | succ n =>
    let j : Fin n := ⟨0,by omega⟩
    let e := Equiv.swap i j.succ
    have := I.prob
    intro h
    have a := h.comp_measurePreserving (Marginal.relabel_preserve (phaseDensity I.p) e)
    have eq : acceleration i ∘ Marginal.relabel e = acceleration j.succ := by
      funext x
      simp only [comp_apply,acceleration,Marginal.relabel_rhs,Marginal.relabel,e,Equiv.swap_apply_left]
    rw [eq] at a
    exact tagged_succ I j a

/-- Infinite second moment for the actual uncut acceleration of each
particle at time zero, under the full iid law for any N ≥ 2. -/
theorem infinite_second_moment (I : Initial) (hn : 2 ≤ n) (i : Fin n) :
    (∫⁻ x, ENNReal.ofReal (‖(Particles.rhs x i).2‖^2) ∂copies (phaseDensity I.p) n) = ⊤ :=
  square_infinite (acceleration_m i) (tagged I hn i)

end
end CoulombR3.Section4.Singularity
