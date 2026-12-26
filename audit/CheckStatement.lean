import CoulombR3

open MeasureTheory Set Filter Function
open scoped ContDiff Topology NNReal ENNReal
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section4 CoulombR3.Section4.Main
open CoulombR3.Section3.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace ManuscriptCheck

-- Use just the statement from the root module. Compare the path supremum
-- in the paper with the norm of the bundled continuous distance function.
def pathSup {n k : ℕ} (Φ : ℝ → PhasePoint → PhasePoint) (T : ℝ) (kn : k ≤ n)
    (x : State n) :=
  sSup ((fun t => Real.sqrt (∑ i : Fin k,
    (‖(motion x t (Fin.castLE kn i)).1 - (Φ t (x (Fin.castLE kn i))).1‖^2 +
    ‖(motion x t (Fin.castLE kn i)).2 - (Φ t (x (Fin.castLE kn i))).2‖^2))) '' Icc 0 T)

lemma path_bound {n k : ℕ} {Φ : ℝ → PhasePoint → PhasePoint} (j : Continuous (uncurry Φ))
    {T : ℝ} (tp : 0 < T) (kn : k ≤ n) (x : State n) :
    pathSup Φ T kn x ≤ uniformError j T kn x := by
  refine csSup_le ((nonempty_Icc.mpr tp.le).image _) ?_
  rintro _ ⟨t,ht,rfl⟩
  simp only [forward x ht.1]
  let d := pathDistance (Marginal.paths T kn x) (coupled j T kn x)
  exact (le_abs_self (d ⟨t,ht⟩)).trans (d.norm_coe_le_norm ⟨t,ht⟩)

-- The original product law, the per-label supremum, the empirical and
-- marginal observables, all rates, and the quantifier order are restated here.
theorem main (f₀ : PhasePoint → ℝ) (compact : HasCompactSupport f₀)
    (smooth : ContDiff ℝ ∞ f₀) (ae_nn : ∀ᵐ z ∂volume, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂Measure.pi (fun _ : Fin n => phaseDensity f₀),
      motion x 0 = x ∧ ∀ t : ℝ, ∀ i : Fin n,
        HasDerivAt (fun s => motion x s i) ((motion x t i).2,
          (1/(n:ℝ)) • ∑ j ∈ Finset.univ.erase i,
            coulombK ((motion x t i).1 - (motion x t j).1)) t ∧
        ∀ j, i ≠ j → 0 < ‖(motion x t i).1 - (motion x t j).1‖) ∧
    ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ = window f₀ ∧
    ∃ P : Background.ClassicalDensity T₀, ∃ Φ : ℝ → PhasePoint → PhasePoint,
    ∃ j : Continuous (uncurry Φ), Dynamics f₀ P Φ ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ → ∀ ε : ℝ, 0 < ε → ε < 1/12 →
    ∃ d c C : ℝ, 0 < d ∧ 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, 0 < n → ∃ E : Set (State n), MeasurableSet E ∧
        1-C*(n:ℝ)^(-d) ≤ (iid f₀ n).real E ∧
        ∀ x ∈ E,
          (∑ i, sSup ((fun t => (‖(motion x t i).1-(Φ t (x i)).1‖ +
            ‖(motion x t i).2-(Φ t (x i)).2‖)^2) '' Icc 0 T)) / (n:ℝ) ≤ (n:ℝ)^(-1+ε) ∧
          (∀ t ∈ Icc 0 T, c*(n:ℝ)^(-(1/6:ℝ)) ≤ W₂ P.f x t ∧
            W₂ P.f x t ≤ C*(n:ℝ)^(-(1/6:ℝ)) ∧
            (∀ i, ‖(motion x t i).2‖ ≤ C) ∧
            (∀ i l, i ≠ l → c/n ≤ ‖(motion x t i).1-(motion x t l).1‖)) ∧
          sSup (energyErrors P.f x '' Icc 0 T) ≤ (n:ℝ)^(-(1/2:ℝ)+ε)) ∧
      (∀ p : ℝ, 1 ≤ p → p < 3 →
        (∀ n : ℕ, 0 < n → MemLp (peakLoss P.f T) (ENNReal.ofReal p) (iid f₀ n)) ∧
        Tendsto (fun n => eLpNorm
          (fun x => sSup ((fun t => W₂ P.f x t ^ 2 + energyErrors P.f x t) '' Icc 0 T))
          (ENNReal.ofReal p) (iid f₀ n)) atTop (𝓝 0)) ∧
      (∀ n k : ℕ, 1 ≤ k → ∀ kn : k ≤ n,
        sSup ((fun t => Marginal.tv
          ((iid f₀ n).map (fun x i => motion x t (Fin.castLE kn i)))
          (Measure.pi (fun _ : Fin k => phaseDensity (P.f t)))) '' Icc 0 T)
          ≤ C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2))) ∧
      ∀ k : ℕ, 1 ≤ k →
        (∀ {n : ℕ} (kn : k ≤ n), MeasurePreserving (coupled j T kn) (iid f₀ n)
          (Measure.pi (fun _ : Fin k => (phaseDensity f₀).map (reference j T)))) ∧
        ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n,
          (iid f₀ n).real {x | δ ≤ pathSup Φ T kn x} < η := by
  have nn : ∀ z, 0 ≤ f₀ z := by
    intro z
    by_contra! neg
    have op : IsOpen {w | f₀ w < 0} := isOpen_lt smooth.continuous continuous_const
    have zero : volume {w | f₀ w < 0} = 0 := by
      simpa only [not_le] using (ae_iff.mp ae_nn)
    exact (op.measure_pos volume ⟨z,neg⟩).ne' zero
  obtain ⟨a,tp,P,Φ,j,b,r⟩ := CoulombR3.mean_field_limit f₀ compact smooth nn mass
  refine ⟨?_,_,tp,rfl,P,Φ,j,b,?_⟩
  · intro n np
    filter_upwards [a n np] with x h
    exact ⟨h.start,fun t i => ⟨h.ode t i,h.collision_free t i⟩⟩
  intro T pos st ε ep sm
  obtain ⟨rates,mom,paths⟩ := r T pos st
  obtain ⟨d,c,C,dp,cp,Cp,hi,tv⟩ := rates ε ep sm
  refine ⟨d,c,C,dp,cp,Cp,?_,fun p lo up => ⟨(mom p lo up).member,(mom p lo up).norm⟩,tv,?_⟩
  · intro n np
    obtain ⟨E,m,l,g⟩ := hi n np
    refine ⟨E,m,l,?_⟩
    intro x hx
    have v := g x hx
    exact ⟨v.trajectory,fun t ht => ⟨(v.wasserstein t ht).1,(v.wasserstein t ht).2,
      v.speeds t ht,v.separation t ht⟩,v.energy⟩
  intro k kp
  have q := paths k kp
  refine ⟨q.product,?_⟩
  intro δ dp η ep
  have := probability_of_mass nn mass
  filter_upwards [q.convergence δ dp η ep] with n hn
  intro kn
  exact lt_of_le_of_lt (measureReal_mono (fun x hx =>
    (show δ ≤ pathSup Φ T kn x from hx).trans (path_bound j pos kn x))) (hn kn)

#print axioms main
end ManuscriptCheck
end
