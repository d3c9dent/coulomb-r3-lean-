import CoulombR12.CycleMotion.Exchange

/-! Joint measurable inversion from the pin record, including the root epoch. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMotion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleLocal
open Spread (stem stem_cut liftOut lift_mp lift_inj Layout)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {S : Finset V}

variable (h : Layout D I) (F : FlowData a T) (H : V → Force T)

def encode (w : (I → ℝ) × (V → PhasePoint)) : Config I :=
  pack w.1 (readout h F H w.1 w.2)

lemma encode_m : Measurable (encode h F H) := by
  have m (i : V) (g : (I → ℝ) × (V → PhasePoint) → ℝ) (mg : Measurable g) :
      Measurable (fun z : (I → ℝ) × (V → PhasePoint) => orbit F.toDensity (H i) (g z) (z.2 i)) :=
    (orbit_m F.toDensity (H i)).comp (mg.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have l : Measurable fun w : (I → ℝ) × (V → PhasePoint) => h.stamp w.1 :=
    h.timed.meas.comp (show Measurable (fun w : (I → ℝ) × (V → PhasePoint) =>
      fun i => (w.1 i,(0:PhasePoint))) by fun_prop)
  refine pack_measurable.comp (measurable_fst.prodMk (show Measurable
    (fun z : (I → ℝ) × (V → PhasePoint) => readout h F H z.1 z.2) from ?_))
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) ?_
  · change Measurable (fun z : (I → ℝ) × (V → PhasePoint) => (readout h F H z.1 z.2).1 i)
    simp only [at_index]
    exact (m _ _ ((measurable_pi_apply i).comp measurable_fst)).sub
      (m _ _ ((measurable_pi_apply i).comp measurable_fst))
  change Measurable (fun z : (I → ℝ) × (V → PhasePoint) => (readout h F H z.1 z.2).2)
  simp only [at_root]
  exact m h.root _ l

lemma encode_b : Bijective (encode h F H) := by
  constructor
  · rintro ⟨t,P⟩ ⟨s,Q⟩ e
    obtain rfl : t = s := congrArg (fun z : Config I => fun i => (z.1 i).1) e
    have y : P = Q := (readout_mp h F H t).2.1
      (congrArg (fun z : Config I => (fun i => (z.1 i).2,z.2)) e)
    rw [y]
  intro y
  let t := fun i => (y.1 i).1
  obtain ⟨P,hP⟩ := (readout_mp h F H t).2.2 (fun i => (y.1 i).2,y.2)
  exact ⟨(t,P),by simp only [encode,hP]; rfl⟩

def coordinates := Equiv.ofBijective _ (encode_b h F H)
def initial (y : Config I) := ((coordinates h F H).symm y).2

lemma inv_m {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (e : X ≃ Y) (m : Measurable e) :
    Measurable e.symm := by
  apply (m.measurableEmbedding e.injective).measurable_comp_iff.mp
  simp
  exact measurable_id

lemma initial_m : Measurable (initial h F H) := by
  let : StandardBorelSpace PhasePoint := inferInstance
  let : StandardBorelSpace RoughPin := inferInstance
  exact (inv_m (coordinates h F H) (encode_m h F H)).snd

lemma restore (t : I → ℝ) (P : V → PhasePoint) :
    initial h F H (pack t (readout h F H t P)) = P :=
  congrArg Prod.snd ((coordinates h F H).symm_apply_apply (t,P))

lemma observe (y : Config I) :
    readout h F H (fun i => (y.1 i).1) (initial h F H y) = (fun i => (y.1 i).2,y.2) := by
  obtain ⟨⟨t,P⟩,rfl⟩ := (encode_b h F H).2 y
  simp only [encode,restore]
  rfl

end
end CoulombR12.CycleMotion
