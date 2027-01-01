import CoulombR12.CycleBox.Weight

/-! Measurable phase observations and two-time costs. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBox
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {p q r u s t d a T : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F G : PhasePoint → PhasePoint}

abbrev Motion := ℝ → PhasePoint → PhasePoint

def field (Z : V → Motion) (τ : V → ℝ) (i v : V) := Z v (τ i)
def energy (K : Set PhasePoint) (U : Motion) (p q r u : ℝ) (t : ℝ × ℝ) :=
  overlapCost volume volume (smooth K (U t.1) p q) (smooth K (U t.2) r u)

lemma meas {X : Type} [MeasurableSpace X] {f : X → ℝ} {U : Motion}
    (m : MeasurableSet K) (h : Measurable (uncurry U)) (mf : Measurable f) :
    Measurable fun x : X × PhasePoint × PhasePoint => smooth K (U (f x.1)) p q x.2 := by
  have e : (fun x : X × PhasePoint × PhasePoint => smooth K (U (f x.1)) p q x.2) =
      ((fun x : X × PhasePoint × PhasePoint => x.2.1) ⁻¹' K ∩
       (fun x => U (f x.1) x.2.1 - x.2.2) ⁻¹' box (2*p) (2*q)).indicator (fun _ => top p q) := by
    funext z
    simp only [smooth,indicator,mem_inter_iff,mem_ofPred_eq,mem_preimage,diff]
  rw [e]
  exact measurable_const.indicator ((m.preimage measurable_snd.fst).inter
    (box_m.preimage ((h.comp ((mf.comp measurable_fst).prodMk measurable_snd.fst)).sub
      measurable_snd.snd)))

lemma energy_m {U : Motion} (m : MeasurableSet K) (h : Measurable (uncurry U)) :
    Measurable (energy K U p q r u) := by
  let A := fun t : ℝ × ℝ => smooth K (U t.1) p q
  let B := fun t : ℝ × ℝ => smooth K (U t.2) r u
  have a := gram_joint volume (A:=A) (B:=A) (meas m h measurable_fst) (meas m h measurable_fst)
  have b := gram_joint volume (A:=B) (B:=B) (meas m h measurable_snd) (meas m h measurable_snd)
  exact (a.mul b).lintegral_prod_right

variable {Z : V → Motion} {p q : V → ℝ}
def score (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion) (p q : V → ℝ)
    (ρ : Measure (V → ℝ)) :=
  ∫⁻ t, ∫⁻ z, weight c K (field Z t) p q z ∂Measure.pi (fun _ => volume) ∂ρ

def slice (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion) (p q : V → ℝ) (b : V)
    (ρ : Measure (V → ℝ)) :=
  ∫⁻ t, energy K (Z b) (p b) (q b) (p (c.after b)) (q (c.after b)) (t b,t (c.after b)) ∂ρ


end
end CoulombR12.CycleBox
