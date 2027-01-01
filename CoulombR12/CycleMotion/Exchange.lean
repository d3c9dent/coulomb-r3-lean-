import CoulombR12.CycleMotion.Diff

/-! Tree readout with an independent reference phase, at fixed dates. -/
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

def exchange (τ : V → ℝ) (s : ℝ) (P : V → PhasePoint) :=
  update (diff F H (stem h.tree h.root h.root) τ P) h.root (orbit F.toDensity (H h.root) s (P h.root))

lemma exchange_mp (τ : V → ℝ) (s : ℝ) :
    MeasurePreserving (exchange h F H τ s) volume volume ∧ Bijective (exchange h F H τ s) := by
  let o := h.root
  let S := Finset.univ.erase o
  let f (P : V → PhasePoint) := orbit F.toDensity (H o) s (P o)
  let g (P : V → PhasePoint) := update P o (f P)
  have d := forward F (H o) s
  have m : MeasurePreserving g volume volume := by
    refine update_mp (μ:=fun _ => volume) (i:=o) (F:=f)
      (d.1.measurable.comp (measurable_pi_apply o)) ?_
    intro P
    simpa [f] using d.1
  have i : Injective g := by
    intro x y e
    funext u
    have p := congrFun e u
    by_cases w : u = o
    · subst u
      apply d.2.1
      simpa [g,f] using p
    simpa [g,w] using p
  have j : Surjective g := by
    intro z
    obtain ⟨x,hx⟩ := d.2.2 (z o)
    refine ⟨update z o x,?_⟩
    funext u
    by_cases w : u = o
    · subst u; simpa [g,f] using hx
    simp [g,w]
  have l : o ∉ S := Finset.notMem_erase _ _
  obtain ⟨v,b⟩ := forest_mp F H (stem_cut h.tree o o S l) τ
  have e : exchange h F H τ s =
      g ∘ patch (diff F H (stem h.tree o o) τ) S := by
    funext P y
    by_cases n : y = o
    · subst y; simp [g,f,patch,l,exchange,← show o = h.root from rfl]
    simp [g,f,patch,S,n,exchange,← show o = h.root from rfl]
  rw [e]
  exact ⟨m.comp v,(show Bijective g from ⟨i,j⟩).comp b⟩

def readout (t : I → ℝ) (P : V → PhasePoint) :=
  liftOut h.index (exchange h F H (h.schedule t) (h.stamp t) P)

lemma readout_mp (t : I → ℝ) :
    MeasurePreserving (readout h F H t) volume (volume.prod volume) ∧ Bijective (readout h F H t) :=
  ⟨(lift_mp _).comp (exchange_mp h F H _ _).1,
    (show Bijective (liftOut (X:=PhasePoint) h.index) from
      ⟨lift_inj _,lift_surj _⟩).comp (exchange_mp h F H _ _).2⟩

lemma at_index (t : I → ℝ) (P : V → PhasePoint) (i : I) :
    (readout h F H t P).1 i =
      orbit F.toDensity (H (h.index i)) (t i) (P (h.index i)) -
      orbit F.toDensity (H (stem h.tree h.root h.root (h.index i))) (t i)
        (P (stem h.tree h.root h.root (h.index i))) := by
  change update _ _ _ (h.index i).val = _
  rw [update_of_ne (h.index i).property,diff,h.at_index]

lemma at_root (t : I → ℝ) (P : V → PhasePoint) :
    (readout h F H t P).2 = orbit F.toDensity (H h.root) (h.stamp t) (P h.root) :=
  update_self _ _ _

end
end CoulombR12.CycleMotion
