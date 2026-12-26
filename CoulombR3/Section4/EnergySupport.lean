import CoulombR3.Section4.EnergyMaximal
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

def inside (B : ExtendedBackground) (x : State n) := ∀ i, B.f 0 (x i) ≠ 0

lemma inside_ae (B : ExtendedBackground) (n : ℕ) :
    ∀ᵐ x ∂samples B (Fin n), inside B x := by
  have := prob (origin B)
  apply sample_ae (μ:=law B 0) (p:=fun z => B.f 0 z ≠ 0)
  rw [ae_iff,law,phaseDensity]
  simp only [ne_eq,not_not]
  have m := measurableSet_eq_fun (B.hf_meas 0) (measurable_const (a:=(0:ℝ)))
  rw [withDensity_apply _ m]
  exact setLIntegral_eq_zero m fun z hz => ENNReal.ofReal_eq_zero.mpr (le_of_eq hz)

lemma ae_high {p : ∀ n, State n → Prop} (h : ∀ n, ∀ᵐ x ∂samples B (Fin n), p n x) :
    High B p := by
  refine ⟨0,1,le_rfl,one_pos,Eventually.of_forall fun n => ?_⟩
  exact (ae_iff.mp (h n)).le.trans bot_le

lemma inside_high (B : ExtendedBackground) : High B fun _ => inside B :=
  ae_high (inside_ae B)

lemma transported (G : Background.Solution a T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    G.extended.f t (G.extended.Φ t z) = G.extended.f 0 z := by
  change G.clippedDensity t (G.Φ t z) = G.clippedDensity 0 z
  rw [G.f_eq ht,G.f_eq G.origin,G.conserved z ht]

lemma inside.flow (h : inside G.extended x) (ht : t ∈ Icc 0 T) (i : Fin n) :
    ‖(G.extended.Φ t (x i)).1‖ + ‖(G.extended.Φ t (x i)).2‖ ≤ G.extended.C0 :=
  G.extended.hf_support t ht _ ((transported G ht _).trans_ne (h i))

lemma inside.base (h : inside B x) (i : Fin n) : ‖x i‖ ≤ B.C0 := by
  rw [Prod.norm_def]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans (B.hf_support 0 (origin B) _ (h i))

end
end CoulombR3.Section4.Energy
