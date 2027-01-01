import CoulombR12.Convergence.Background

/-! The trajectory estimate used by the last section of R12.
The measure is the product of the *original* density at time zero.
The event is not assumed to factor at any positive time. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a T ε : ℝ} {B : IntervalBackground} {y : State n}

def samples (B : IntervalBackground) (V : Type) [Fintype V] :=
  Measure.pi fun _ : V => phaseDensity (B.f 0)

scoped instance prob (B : IntervalBackground) (V : Type) [Fintype V] :
    IsProbabilityMeasure (samples B V) := by
  have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  unfold samples
  infer_instance

def trial (B : IntervalBackground) (n : ℕ) : CharacteristicSample B.toVlasovBackground n (State n) where
  P := samples B (Fin n)
  hP := prob ..
  Z i y := y i
  hZ_meas := measurable_pi_apply
  hZ_iIndep := by
    have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
    exact ProbabilityTheory.iIndepFun_pi (μ:=fun _ : Fin n => phaseDensity (B.f 0))
      (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  hZ_law i := by
    have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
    exact (measurePreserving_eval (fun _ : Fin n => phaseDensity (B.f 0)) i).map_eq

variable {u v : ∀ n : ℕ, State n → Prop}

def High (B : IntervalBackground) (u : ∀ n : ℕ, State n → Prop) :=
  Decay (fun n => samples B (Fin n) {y | ¬u n y})

namespace High

lemma limit (h : High B u) : Tendsto (fun n => samples B (Fin n) {y | ¬u n y}) atTop (𝓝 0) :=
  Decay.limit h

lemma both (h : High B u) (g : High B v) : High B fun n y => u n y ∧ v n y := by
  unfold High at *
  refine (h.add g).mono (Eventually.of_forall fun n => ?_)
  exact (measure_mono (show {y | ¬(u n y ∧ v n y)} ⊆ {y | ¬u n y} ∪ {y | ¬v n y} by
    simp only [subset_def,mem_ofPred_eq,mem_union]; tauto)).trans (measure_union_le _ _)

lemma mono (h : High B u) (f : ∀ᶠ n : ℕ in atTop, ∀ y, u n y → v n y) : High B v := by
  unfold High at *
  refine h.mono ?_
  filter_upwards [f] with n a
  exact measure_mono fun y z g => z (a y g)

lemma realBound {f : ℕ → ℝ} (a : Decay (fun n => ENNReal.ofReal (f n)))
    (g : ∀ᶠ n : ℕ in atTop, (samples B (Fin n)).real {y | ¬u n y} ≤ f n) : High B u := by
  refine a.mono ?_
  filter_upwards [g] with n h
  exact (ofReal_measureReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal h)

lemma success {f : ℕ → ℝ} (a : Decay (fun n => ENNReal.ofReal (f n)))
    (g : ∀ᶠ n : ℕ in atTop, ∃ E, MeasurableSet E ∧
      1 - f n ≤ (samples B (Fin n)).real E ∧ ∀ y ∈ E, u n y) : High B u := by
  apply realBound a
  filter_upwards [g] with n w
  obtain ⟨E,m,b,t⟩ := w
  apply (measureReal_mono (show {y | ¬u n y} ⊆ Eᶜ from fun y z l => z (t y l))).trans
  rw [probReal_compl_eq_one_sub m]
  linarith

def domain (B : IntervalBackground) (u : ∀ n : ℕ, State n → Prop) (n : ℕ) :=
  (toMeasurable (samples B (Fin n)) {y | ¬u n y})ᶜ

lemma dom_meas : MeasurableSet (domain B u n) := (measurableSet_toMeasurable _ _).compl

lemma valid (v : y ∈ domain B u n) : u n y :=
  by_contra fun h => v (subset_toMeasurable _ _ h)

lemma full (h : High B u) : High B fun n y => y ∈ domain B u n := by
  unfold High domain
  simp only [mem_compl_iff,not_not,ofPred_mem_eq,measure_toMeasurable]
  exact h

end High

namespace Rates

def residual (B : IntervalBackground) (y : State n) (i : Fin n) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, ((rhs (run y u) i).2 - B.E u (run y u i).1)

def atTime (B : IntervalBackground) (y : State n) (i : Fin n) (t : ℝ) :=
  ‖(run y t i).1 - (B.Φ t (y i)).1‖ +
  ‖(run y t i).2 - (B.Φ t (y i)).2‖ + ‖residual B y i t‖

def error (B : IntervalBackground) (y : State n) (i : Fin n) :=
  bulkSupOn (atTime B y i) B.T

lemma atTime_nn (B : IntervalBackground) (y : State n) (i : Fin n) (t : ℝ) :
    0 ≤ atTime B y i t := by unfold atTime;positivity

structure Good (B : IntervalBackground) (C c ε : ℝ) (y : State n) : Prop where
  init : y ∈ safe 0
  phase : ∀ t ∈ Icc 0 B.T, ∀ i, ‖run y t i‖ ≤ C
  apart : ∀ t ∈ Icc 0 B.T, ∀ i j, i ≠ j → c/n ≤ ‖diff (run y t) i j‖
  sup : ∀ i, ∀ t ∈ Icc 0 B.T, atTime B y i t ≤ error B y i
  strong : (∑ i, error B y i ^ 2) / n ≤ (n:ℝ)^(-1+ε)

/-- The input needed for the empirical, energy and tagged conclusions. -/
def Input (G : FlowData a T) (ε : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ High G.extended (fun _ => Good G.extended C c ε)

/-- Unconditional under the short-time field bound, also for C¹,¹ data. -/
theorem small (G : FlowData a T) (ep : 0 < ε)
    (budget : ∫ t in Icc 0 T, (t+a)*G.D₀ t ≤ 1/16) : Input G ε := by
  let S := (G.positive G.ha G.haT G.hT budget).solution
  obtain ⟨C,c,hC,hc,h⟩ := CoulombR3.Section4.Rates.proposition_4_1_rates S ep
  refine ⟨C,c,hC,hc,?_⟩
  let u : ∀ n : ℕ, State n → Prop := fun _ => CoulombR3.Section4.Rates.Good S.extended C c ε
  have h' : High G.extended u := h
  apply h'.mono
  exact Eventually.of_forall fun n y hy => ⟨hy.init,hy.phase,hy.apart,hy.sup,hy.strong⟩

end Rates
end
end CoulombR12
