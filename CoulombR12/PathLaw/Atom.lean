import CoulombR12.Convergence.Observables

/-! The initial acceleration fixes any one of the other particle positions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Particles
open CoulombR3.Section4.Main (iid SolvesA acceleration motion reference)
open CoulombR3.Section4.Marginal (tv gaps tv_one paths paths_m)
open scoped Interval
variable {n k : ℕ} {T : ℝ} {P : Density T} {Φ : ℝ → PhasePoint → PhasePoint}
    {i j : Fin n} {x y : State n} {f₀ : PhasePoint → ℝ}

/-- The diagonal convention K(0) = 0 also gives an injective kernel. -/
theorem injective : Injective coulombK := by
  intro x y h
  have e := congrArg (fun z : R3 => ‖z‖) h
  simp only [norm_coulombK,inv_inj] at e
  have n : ‖x‖ = ‖y‖ := by nlinarith [norm_nonneg x,norm_nonneg y]
  by_cases z : ‖x‖ = 0
  · rw [norm_eq_zero.mp z,norm_eq_zero.mp (n.symm.trans z)]
  unfold coulombK at h
  rw [← n] at h
  exact (smul_right_injective R3 (inv_ne_zero (pow_ne_zero 3 z))) h

lemma unique_position (ne : i ≠ j) (same : ∀ l, l ≠ j → x l = y l)
    (a : acceleration x i = acceleration y i) : (x j).1 = (y j).1 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  let s := Finset.univ.erase i
  have m : j ∈ s := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have b : ∑ l ∈ s, coulombK ((x i).1-(x l).1) =
      ∑ l ∈ s, coulombK ((y i).1-(y l).1) :=
    smul_right_injective R3 (by positivity : (1:ℝ)/n ≠ 0) a
  have r : ∑ l ∈ s.erase j, coulombK ((x i).1-(x l).1) =
      ∑ l ∈ s.erase j, coulombK ((y i).1-(y l).1) := by
    exact Finset.sum_congr rfl fun l h => by rw [same i ne,same l (Finset.mem_erase.mp h).1]
  rw [← Finset.add_sum_erase _ _ m,← Finset.add_sum_erase s
    (fun l => coulombK ((y i).1-(y l).1)) m,r,same i ne] at b
  exact sub_right_injective (injective (add_right_cancel b))

theorem slice_null (f₀ : PhasePoint → ℝ) (s : Set PhasePoint)
    (h : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1) : phaseDensity f₀ s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact measure_empty
  apply (withDensity_absolutelyContinuous volume _)
  refine measure_mono_null (t:={x.1} ×ˢ (univ : Set R3))
    (fun y hy => ⟨h y hy x hx,trivial⟩) ?_
  rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]

end
end CoulombR12.PathLaw
