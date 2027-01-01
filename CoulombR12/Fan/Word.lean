import CoulombR12.Fan.Pay

/-! Ordered internal samples of a path. A trail enforces all remaining links and its right endpoint. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open scoped Initial
abbrev Sample (k : ℕ) := Fin k → PhasePoint
def distn (μ : Measure PhasePoint) (k : ℕ) := Measure.pi (fun _ : Fin k => μ)
instance prob (μ : Measure PhasePoint) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (distn μ k) := by unfold distn; infer_instance

variable {μ : Measure PhasePoint} [IsProbabilityMeasure μ]
    {V W I : Set PhasePoint} {E : Set (PhasePoint × PhasePoint)} {K C L₁ : ℝ}

theorem head (μ : Measure PhasePoint) [IsProbabilityMeasure μ] {G : Set (Sample (k+1))}
    {H : Set (Sample k)} (g : MeasurableSet G) (h : MeasurableSet H)
    (e : ∀ x ∈ G, Fin.tail x ∈ H)
    (i : ∀ z ∈ H, μ.real {x | Fin.cons x z ∈ G} ≤ C) :
    (distn μ (k+1)).real G ≤ (distn μ k).real H * C := by
  let a := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => PhasePoint) 0
  have j : MeasurePreserving a (distn μ (k+1)) (μ.prod (distn μ k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0
  have b := j.symm a
  rw [← b.measureReal_preimage g.nullMeasurableSet]
  have r (x : PhasePoint) (z : Sample k) : a.symm (x,z) = Fin.cons x z :=
    Fin.insertNth_zero' x z
  apply factor (g.preimage a.symm.measurable) h
  · rintro ⟨x,z⟩ w
    change a.symm (x,z) ∈ G at w
    rw [r] at w
    simpa only [Fin.tail_cons] using e _ w
  · intro z hz
    have l : (fun x => (x,z)) ⁻¹' (a.symm ⁻¹' G) = {x | Fin.cons x z ∈ G} := by
      ext x
      simp only [mem_preimage,r,mem_ofPred_eq]
    rw [l]
    exact i z hz

def trail (E : Set (PhasePoint × PhasePoint)) (V : Set PhasePoint) (k : ℕ) :=
  {z : Sample (k+1) | z (Fin.last _) ∈ V ∧ ∀ i : Fin k, (z i.castSucc,z i.succ) ∈ E}

def word (I : Set PhasePoint) (E : Set (PhasePoint × PhasePoint)) (V : Set PhasePoint) (k : ℕ) :=
  {z : Sample (k+1) | z 0 ∈ I ∧ z ∈ trail E V k}

lemma trail_meas (m : MeasurableSet E) (v : MeasurableSet V) (k : ℕ) :
    MeasurableSet (trail E V k) := by

  have h (i : Fin (k+1)) : Measurable (fun z : Sample (k+1) => z i) := measurable_pi_apply _
  have t : MeasurableSet {z : Sample (k+1) | ∀ i : Fin k, (z i.castSucc,z i.succ) ∈ E} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => m.preimage ((h i.castSucc).prodMk (h i.succ))
  exact (v.preimage (h (Fin.last k))).inter t

lemma word_meas (l : MeasurableSet I) (m : MeasurableSet E) (v : MeasurableSet V) (k : ℕ) :
    MeasurableSet (word I E V k) :=
  (l.preimage (measurable_pi_apply 0)).inter (trail_meas m v k)

lemma drop {x : Sample (k+2)} (hx : x ∈ trail E V (k+1)) :
    Fin.tail x ∈ trail E V k := by
  refine ⟨hx.1,fun i => ?_⟩
  exact hx.2 i.succ

lemma step {x : Sample (k+2)} (hx : x ∈ trail E V (k+1)) :
    (x 0,Fin.tail x 0) ∈ E := hx.2 0

lemma neighbor {x : PhasePoint} {z : Sample (k+1)} (hx : Fin.cons x z ∈ trail E V (k+1)) :
    (x,z 0) ∈ E := by
  simpa only [Fin.cons_zero,Fin.tail_cons] using step hx

lemma prev {x : PhasePoint} {z : Sample k} (hx : Fin.cons x z ∈ word I E V k) :
    x ∈ I := by simpa only [Fin.cons_zero] using hx.1

lemma first {x : Sample 1} (h : x ∈ trail E V 0) : x 0 ∈ V := h.1

end
end CoulombR12.Fan
