import CoulombR12.Statement.Weights
import CoulombR12.MainTheorem

/-! Equivalence of all hypotheses and uniqueness of the tagged characteristic. -/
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

/-- Quantifiers in the hypothesis of Theorem A. The functions θ and Γ
are chosen before the conclusions quantify ε, N and k. -/
def WeightsExist (f₀ : PhasePoint → ℝ) (Q : Tower.First T) : Prop :=
  ∃ θ Γ : PhasePoint → ℝ, LocallyLipschitz θ ∧ LocallyLipschitz Γ ∧
    (∀ z, 0 ≤ θ z ∧ θ z ≤ Γ z ∧ Γ z ≤ 1) ∧
    M f₀ θ ∧ E T (phase Q) θ Γ ∧ W T (phase Q) Γ

theorem conditions_iff {f₀ : PhasePoint → ℝ} (c : Continuous f₀)
    (Q : Tower.First T) (P : Density T) (e : P.f = Q.f) :
    WeightsExist f₀ Q ↔ ∃ w : Weights, massCondition w (phaseDensity f₀) ∧
      elasticCondition w P ∧ returnCondition w P := by
  constructor
  · rintro ⟨θ,Γ,a,b,l,m,h,r⟩
    let w : Weights := ⟨θ,Γ,a,b,fun z => (l z).1,fun z => (l z).2.1,fun z => (l z).2.2⟩
    exact ⟨w,(mass_iff w c).mpr m,(elastic_iff Q P e w).mpr h,(return_iff Q P e w).mpr r⟩
  rintro ⟨w,m,h,r⟩
  exact ⟨w.θ,w.Γ,w.θ_lip,w.Γ_lip,fun z => ⟨w.θ_nn z,w.order z,w.Γ_le z⟩,
    (mass_iff w c).mp m,(elastic_iff Q P e w).mp h,(return_iff Q P e w).mp r⟩

theorem phase_start (Q : Tower.First T) (tn : 0 ≤ T) (z : PhasePoint) :
    phase Q 0 0 z = z := by
  rw [(phase_solves Q (left_mem_Icc.mpr tn) z).2 0 (left_mem_Icc.mpr tn),
    intervalIntegral.integral_same,add_zero]

theorem coupled_phase {f₀ : PhasePoint → ℝ} {Φ : ℝ → PhasePoint → PhasePoint}
    {P : Density T} (Q : Tower.First T) (e : P.f = Q.f)
    (h : Main.Dynamics f₀ P Φ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Φ t = phase Q 0 t := by
  have tn := ht.1.trans ht.2
  have hz := left_mem_Icc.mpr tn
  let L : ℝ≥0 := ⟨Box.K Q.c₀ Q.cf,(Box.kp _ _).le⟩
  have l (s : ℝ) (hs : s ∈ Ico 0 T) : LipschitzOnWith L (Box.vector Q.f s) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z _ w _
    rw [dist_eq_norm,dist_eq_norm]
    exact Q.jet.vlip s (Ico_subset_Icc_self hs) z w
  funext z
  have deriv (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivWithinAt (fun s => Φ s z)
      (Box.vector Q.f u (Φ u z)) (Icc 0 T) u := by
    rw [Box.vector,← e,(h.poisson u hu _).2]
    exact h.ode u hu z
  have der (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivWithinAt (fun s => phase Q 0 s z)
      (Box.vector Q.f u (phase Q 0 u z)) (Icc 0 T) u := by
    have c := Q.jet.vc _ (phase_solves Q hz z).1
    have j := c.integrableOn_Icc (μ := volume)
    have m := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem j.aestronglyMeasurable
      (self_mem_nhdsWithin (s:=Icc 0 T) (a:=u))
    let : Fact (u ∈ Icc 0 T) := ⟨hu⟩
    have d := (intervalIntegral.integral_hasDerivWithinAt_right (s:=Icc 0 T)
      (j.mono_set (uIcc_subset_Icc hz hu)).intervalIntegrable m (c u hu)).const_add z
    exact d.congr (fun _ hs => (phase_solves Q hz z).2 _ hs) ((phase_solves Q hz z).2 u hu)
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ) l
    (fun u hu => (deriv u hu).continuousWithinAt)
    (fun u hu => (deriv u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) (fun _ _ => trivial)
    (phase_solves Q hz z).1
    (fun u hu => (der u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) (fun _ _ => trivial)
    ((h.start z).trans (phase_start Q tn z).symm) ht

end
end CoulombR12.Statement
