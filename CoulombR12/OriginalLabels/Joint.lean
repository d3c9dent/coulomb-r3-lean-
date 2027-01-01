import CoulombR12.OriginalLabels.Force

/-! Propositions p:rates and p:limits and the bound in p:tv on a common event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OriginalLabels
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background.Picard CoulombR3.Section2.Particles
open CoulombR3.Section3.Orbit
open CoulombR3.Section4.Main (motion forward iid W₂ energyErrors variation same_sup)
open Statement
variable {T a t ε A l c C d : ℝ} {n : ℕ} {x : State n} {i j : Fin n}
    {G : FlowData a T} {Q : Tower.First T}

open CoulombR3.Section4.Main (SolvesA solvesA probability_of_mass)
open CoulombR3.Section4.MeanField (power_mono tv_mono)

/-- All estimates on a single measurable event under the original law.
The input solution here has only the first-derivative data of a classical
solution. The hypothesis on the weights is exactly (M), (E), (W). -/
theorem joint_event (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1)
    (tp : 0 < T) (tu : T ≤ 1) (Q : Tower.First T)
    (initial : Q.f 0 = f₀) (hyp : WeightsExist f₀ Q)
    (ep : 0 < ε) (es : ε < 1/12) :
    ∃ c C d : ℝ, 0 < c ∧ 0 < C ∧ 0 < d ∧
      (∀ n : ℕ, 0 < n → ∃ H : Set (State n), MeasurableSet H ∧
        1-C*(n:ℝ)^(-d) ≤ (iid f₀ n).real H ∧ ∀ x ∈ H,
          SolvesA x ∧
          (∀ i, BoundedVariationOn (fun t => (motion x t i).2) (Icc 0 T) ∧
            total x T i ≤ C) ∧
          (∑ i, labelError Q x i ^ 2) / n ≤ (n:ℝ)^(-1+ε) ∧
          ∀ t ∈ Icc 0 T, c*(n:ℝ)^(-(1/6:ℝ)) ≤ W₂ Q.f x t ∧
            W₂ Q.f x t ≤ C*(n:ℝ)^(-(1/6:ℝ)) ∧
            energyErrors Q.f x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε)) ∧
      (∀ n k : ℕ, 1 ≤ k → ∀ kn : k ≤ n,
        bulkSupOn (variation f₀ Q.f kn) T ≤
          C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2))) := by
  let I : C11.Datum := ⟨f₀,compact,regular,nonnegative,probability_of_mass nonnegative mass⟩
  obtain ⟨P,e⟩ := C11.realize I Q initial tp.le
  have f : P.f 0 = f₀ := (congrFun e 0).trans initial
  obtain ⟨w,m,b,r⟩ := (conditions_iff regular.1.continuous Q P e).mp hyp
  let G : FlowData T T := ⟨P,tp,le_rfl,tu⟩
  have v := ofFlow_valid G P rfl rfl
  have dyn := Main.dynamics I v tp f
  have hΦ : ∀ t ∈ Icc 0 T, G.extended.Φ t = phase Q 0 t := coupled_phase Q e dyn
  obtain ⟨A,l,c,D,d,_,_,cp,Dp,dp,h⟩ :=
    Rates.joint_estimates G w ⟨by change Returns.massCondition w (phaseDensity (P.f 0)); rwa [f],b,r⟩ ep es
  let C := max A D
  have lo : D ≤ C := le_max_right ..
  refine ⟨c,C,d,cp,Dp.trans_le lo,dp,?_,?_⟩
  · intro n np
    obtain ⟨H,j,u,g⟩ := h.event n np
    have u' : 1-D*(n:ℝ)^(-d) ≤ (iid f₀ n).real H := by rw [← Main.sample_eq v tp.le f]; exact u
    refine ⟨H,j,(sub_le_sub_left (power_mono np Dp.le lo le_rfl) _).trans u',?_⟩
    intro x hx
    obtain ⟨s,z⟩ := g x hx
    refine ⟨solvesA (by exact_mod_cast np) s.init,?_,strong (G:=G) e np hΦ s,?_⟩
    · intro i
      obtain ⟨w,k⟩ := truebounds s i
      exact ⟨w,k.trans (le_max_left ..)⟩
    intro t ht
    rw [← e,← (Main.actual_cost v np x ht).2,← Main.errors_eq v x ht]
    obtain ⟨a,b,h⟩ := z t ht
    exact ⟨a,b.trans (mul_le_mul_of_nonneg_right lo (by positivity)),h⟩
  intro n k kp kn
  have np := kp.trans kn
  have t : (ofFlow G).TotalVariation ε C d := tv_mono (F:=ofFlow G) h.marginal Dp.le lo (le_refl d) (le_refl ε)
  rw [← e,← same_sup (g:=(ofFlow G).distance kn) (fun _ ht => Main.variation_eq v f np kn ht)]
  exact t.supremum tp.le kp kn

end
end CoulombR12.OriginalLabels
