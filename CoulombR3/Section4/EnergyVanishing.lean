import CoulombR3.Section4.EnergyUniform
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


open TreeVolume
variable {u : ∀ n : ℕ, State n → Prop} {g : ∀ n : ℕ, State n → ℝ} {r₀ : ℕ → ℝ}

lemma fail_limit (h : High B u) :
    Tendsto (fun n => (samples B (Fin n)).real (High.domain B u n)ᶜ) atTop (𝓝 0) := by
  have l := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.full.limit
  rw [ENNReal.toReal_zero] at l
  exact l

def Vanishes (B : ExtendedBackground) (g : ∀ n : ℕ, State n → ℝ) (p : ℝ) :=
  (∀ᶠ n : ℕ in atTop, MemLp (g n) (ENNReal.ofReal p) (samples B (Fin n))) ∧
  Tendsto (fun n => ∫ x, ‖g n x‖ ^ p ∂samples B (Fin n)) atTop (𝓝 0) ∧
  Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) (samples B (Fin n))) atTop (𝓝 0)

theorem from_moment (hp : 0 < p) (pb : p < b)
    (h : High B u) (small : Tendsto r₀ atTop (𝓝 0)) (nn : ∀ n, 0 ≤ r₀ n)
    (data : ∀ᶠ n : ℕ in atTop,
      AEMeasurable (g n) (samples B (Fin n)) ∧
      Integrable (fun x => ‖g n x‖^b) (samples B (Fin n)) ∧
      (∫ x, ‖g n x‖^b ∂samples B (Fin n)) ≤ C ∧
      ∀ᵐ x ∂samples B (Fin n), u n x → ‖g n x‖ ≤ r₀ n) : Vanishes B g p := by
  have i : ∀ᶠ n : ℕ in atTop, Integrable (fun x => ‖g n x‖^p) (samples B (Fin n)) :=
    data.mono fun _ a => integrable_norm_rpow_of_le a.1.aestronglyMeasurable
      hp.le (hp.trans pb).le pb.le a.2.1
  have m : Tendsto (fun n => ∫ x, ‖g n x‖ ^ p ∂samples B (Fin n)) atTop (𝓝 0) := by
    have w := zero_power (fail_limit h)
      (show 0 < 1-p/b by rw [sub_pos];exact (div_lt_one (hp.trans pb)).mpr pb)
    have v := (zero_power small hp).add (w.const_mul (C^(p/b)))
    rw [mul_zero,add_zero] at v
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x =>
      Real.rpow_nonneg (norm_nonneg _) _) ?_ v
    filter_upwards [data] with n a
    apply split_event a.1 hp pb a.2.1 a.2.2.1 High.dom_meas (nn n)
    exact a.2.2.2.mono fun x e b => e (High.valid b)
  refine ⟨(data.and i).mono (fun n h => (lp_real h.1.1 hp).mpr h.2),m,?_⟩
  have e := ENNReal.tendsto_ofReal (zero_power m (show 0 < 1/p by positivity))
  rw [ENNReal.ofReal_zero] at e
  exact e.congr' ((data.and i).mono fun n h => (lp_integral h.1.1 hp h.2).symm)

end
end CoulombR3.Section4.Energy
