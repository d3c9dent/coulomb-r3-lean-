import CoulombR3.Section4.MarginalCondition
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}


lemma idle (h : x ∉ safe 0) (t : ℝ) : run x t = x := by
  rw [run,dite_eq_right (fun a => h a.2)]
  
lemma evolve_inj (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Injective (fun x : State n => run x t) := by
  intro x y e
  change run x t = run y t at e
  by_cases h : x ∈ safe 0
  · by_cases g : y ∈ safe 0
    · exact run_inj np ht h g e
    rw [idle g] at e
    exact (g (e ▸ safe_run np h ht)).elim
  rw [idle h] at e
  by_cases g : y ∈ safe 0
  · exact (h (e.symm ▸ safe_run np g ht)).elim
  exact e.trans (idle g t)

def reverseAt (t : ℝ) : State n → State n :=
  Function.extend (fun x => run x t) id (fun _ => 0)

lemma evolve_emb (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    MeasurableEmbedding (fun x : State n => run x t) := by
  refine ⟨evolve_inj np ht,run_meas np ht,?_⟩
  intro s m
  let U := Particles.safe (n:=n) 0
  have a : MeasurableSet U := (open_safe 0).measurableSet
  have g : (fun x => run x t) '' (s \ U) = s \ U := by
    apply Set.EqOn.image_eq_self
    exact fun _x hx => idle hx.2 t
  rw [←inter_union_sdiff s U,image_union,g]
  exact (run_image np ht inter_subset_right (m.inter a)).union (m.diff a)

lemma reverse_m (np : 0 < (n:ℝ)) (ht : 0 ≤ t) : Measurable (reverseAt (n:=n) t) :=
  (evolve_emb np ht).measurable_extend
    measurable_id measurable_const

lemma reverse_run (np : 0 < (n:ℝ)) (ht : 0 ≤ t) (x : State n) :
    reverseAt t (run x t) = x := (evolve_inj np ht).extend_apply id (fun _ => 0) x

def reference (B : ExtendedBackground) (t : ℝ) (x : State n) : State n :=
  fun i => B.Φ t (x i)

lemma ref_m (B : ExtendedBackground) (t : ℝ) (n : ℕ) :
    Measurable (reference (n:=n) B t) :=
  Measurable.of_eval fun i => (B.hΦ_meas t).comp (measurable_pi_apply i)

def recovered (B : ExtendedBackground) (t : ℝ) (x : State n) :=
  reference B t (reverseAt t x)

lemma recovered_m (B : ExtendedBackground) (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Measurable (recovered (n:=n) B t) := (ref_m B t n).comp (reverse_m np ht)

def productWeight (f : PhasePoint → ℝ) (x : State n) := ∏ i, ENNReal.ofReal (f (x i))

lemma weight_m {f : PhasePoint → ℝ} (m : Measurable f) (n : ℕ) :
    Measurable (productWeight (n:=n) f) :=
  measurable_tensor (fun _ => m.ennreal_ofReal)

lemma product_density {f : PhasePoint → ℝ} (m : Measurable f) (n : ℕ) :
    copies (phaseDensity f) n = volume.withDensity (productWeight f) :=
  density_pi (fun _ => volume) (fun _ z => ENNReal.ofReal (f z))
    (fun _ => m.ennreal_ofReal) (fun _ _ => ENNReal.ofReal_ne_top)

lemma weight_run (G : Background.Solution a T) (np : 0 < (n:ℝ))
    (ht : t ∈ Icc 0 T) (x : State n) :
    productWeight (G.extended.f t) (recovered G.extended t (run x t)) =
    productWeight (G.extended.f 0) x := by
  rw [recovered,reverse_run np ht.1]
  simp only [productWeight,reference,transported G ht]

end
end CoulombR3.Section4.Marginal
