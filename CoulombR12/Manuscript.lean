import CoulombR12.TheoremA

/-! An expanded statement of the main theorem for comparison with thm:main.
The hypotheses and rates below are specified independently of WeightsExist,
Hypotheses, NormalizedWeighted, RatesOn, OnEvent and Conclusions.
The projection from theorem_A checks the constants, quantifiers, events
and normalization against these formulas. -/

open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background.Picard CoulombR3.Section2.Particles
open CoulombR3.Section4.Averages (copies)
open CoulombR3.Section4.Main (motion iid W₂ energyErrors variation peakLoss
  reference coupled uniformError)
namespace CoulombR12
noncomputable section
open Statement
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096

/-- The global assertion and all three parts of the weighted limit. -/
theorem paper_statement (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀)
    (diff : Differentiable ℝ f₀)
    (lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ z z', ‖fderiv ℝ f₀ z - fderiv ℝ f₀ z'‖ ≤ L*‖z-z'‖)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂Measure.pi (fun _ : Fin n => phaseDensity f₀),
      motion x 0 = x ∧
      (∀ t : ℝ, ∀ i, HasDerivAt (fun s => motion x s i)
        ((motion x t i).2,(1/(n:ℝ)) • ∑ j ∈ Finset.univ.erase i,
          coulombK ((motion x t i).1 - (motion x t j).1)) t) ∧
      (∀ t : ℝ, ∀ i j, i ≠ j → 0 < ‖(motion x t i).1 - (motion x t j).1‖)) ∧
    ∀ T : ℝ, 0 ≤ T → ∀ Q : Tower.First T, Q.f 0 = f₀ →
      (∃ θ Γ : PhasePoint → ℝ, LocallyLipschitz θ ∧ LocallyLipschitz Γ ∧
        (∀ z, 0 ≤ θ z ∧ θ z ≤ Γ z ∧ Γ z ≤ 1) ∧
        (∀ A : ℝ, 0 < A →
          (∫⁻ z, ENNReal.ofReal (f₀ z) * (ENNReal.ofReal (θ z)) ^ (-A)) < ⊤) ∧
        (∀ R : ℝ, 0 < R → ∃ c b : ℝ, 0 < c ∧ 1 ≤ b ∧
          ∀ s ∈ Icc 0 T, ∀ x v w u u' : R3, ‖x‖ ≤ R → ‖v‖ ≤ R → ‖w‖ ≤ R →
            ‖u‖ ≤ R → ‖u'‖ ≤ R → v+w = u+u' → ‖v-w‖ = ‖u-u'‖ →
            c * (min (θ (phase Q s 0 (x,v))) (θ (phase Q s 0 (x,w)))) ^ b ≤
              max (Γ (phase Q s 0 (x,u))) (Γ (phase Q s 0 (x,u')))) ∧
        (∀ R d η : ℝ, 0 < R → 0 < d → 0 < η → ∃ k C : ℝ, 1 ≤ k ∧
          ∀ r : ℝ, 0 < r → r < 1 →
          (∫ st in {st : ℝ × ℝ | st.1 ∈ Icc 0 T ∧ st.2 ∈ Icc 0 T ∧ d ≤ |st.2-st.1|},
            ∫ p in ((ball 0 R ×ˢ ball 0 R ×ˢ ball 0 R) : Set (R3 × R3 × R3)),
              if ‖(phase Q st.1 st.2 (p.1,p.2.1)).1 - (phase Q st.1 st.2 (p.1,p.2.2)).1‖ ≤ r
              then (Γ (phase Q st.1 0 (p.1,p.2.1)) * Γ (phase Q st.1 0 (p.1,p.2.2))) ^ k
              else 0) ≤ C * r ^ (3-η))) →
      ∃ hc : Continuous (uncurry (coupledFlow Q)),
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → ∃ d c C : ℝ, 0 < d ∧ 0 < c ∧ 0 < C ∧
          (∀ n : ℕ, 0 < n → ∃ H : Set (State n), MeasurableSet H ∧
            1-C*(n:ℝ)^(-d) ≤ (iid f₀ n).real H ∧ ∀ x ∈ H,
              (∑ i, bulkSupOn (fun t =>
                (‖(motion x t i).1 - (coupledFlow Q t (x i)).1‖ +
                 ‖(motion x t i).2 - (coupledFlow Q t (x i)).2‖)^2) T) / (n:ℝ)
                ≤ (n:ℝ)^(-1+ε) ∧
              (∀ t ∈ Icc 0 T, c*(n:ℝ)^(-(1/6:ℝ)) ≤ W₂ Q.f x t ∧
                W₂ Q.f x t ≤ C*(n:ℝ)^(-(1/6:ℝ))) ∧
              (∀ t ∈ Icc 0 T, ∀ i, ‖(motion x t i).2‖ ≤ C) ∧
              (∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → c/n ≤ ‖(motion x t i).1 - (motion x t j).1‖) ∧
              bulkSupOn (energyErrors Q.f x) T ≤ (n:ℝ)^(-(1/2:ℝ)+ε)) ∧
          (∀ n k : ℕ, 1 ≤ k → ∀ kn : k ≤ n,
            bulkSupOn (variation f₀ Q.f kn) T ≤
              C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2)))) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 →
          (∀ n : ℕ, 0 < n → MemLp (peakLoss Q.f T) (ENNReal.ofReal p) (iid f₀ n)) ∧
          Tendsto (fun n => eLpNorm (peakLoss Q.f T) (ENNReal.ofReal p) (iid f₀ n)) atTop (𝓝 0)) ∧
        (∀ k : ℕ, 1 ≤ k →
          (∀ {n : ℕ} (kn : k ≤ n), MeasurePreserving (coupled hc T kn) (iid f₀ n)
            (copies ((phaseDensity f₀).map (reference hc T)) k)) ∧
          (∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n,
            (iid f₀ n).real {x | δ ≤ uniformError hc T kn x} < η)) := by
  obtain ⟨global,localLimit⟩ := theorem_A f₀ compact ⟨diff,lip⟩ nonnegative mass
  constructor
  · intro n hn
    filter_upwards [global n hn] with x hx
    exact ⟨hx.start,hx.ode,hx.collision_free⟩
  intro T tn Q initial weights
  obtain ⟨hc,rates,moments,paths⟩ := localLimit T tn Q initial weights
  refine ⟨hc,?_,fun p p₁ p₃ => ⟨(moments p p₁ p₃).member,(moments p p₁ p₃).norm⟩,
    fun k kp => ⟨(paths k kp).product,(paths k kp).convergence⟩⟩
  intro ε ep es
  obtain ⟨d,c,C,dp,cp,Cp,common,tv⟩ := rates ε ep es
  refine ⟨d,c,C,dp,cp,Cp,?_,tv⟩
  intro n hn
  obtain ⟨H,m,pr,event⟩ := common n hn
  refine ⟨H,m,pr,?_⟩
  intro x hx
  have a := event x hx
  exact ⟨a.trajectory,a.wasserstein,a.speeds,a.separation,a.energy⟩

end
end CoulombR12
