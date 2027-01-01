import CoulombR12.CycleRotate.Flow

/-! Joint measurability, exact centering and preservation of the root integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleRotate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Returns CycleMotion CycleLocal
open Spread (Loop skim skim_m roundTrip Layout stem ringOf line)
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
    {a T C δ b d s : ℝ} {u v i j r : V} {l : 2 ≤ D.dist u v}
    {F : FlowData a T} {H : V → Force T} {K : Set PhasePoint}
    {h : Layout D I} {x y : I → RoughPin} {p q : PhasePoint} {z : Config I}

def turn (h : Layout D I) (F : FlowData a T) (H : V → Force T)
    (i : V) (z : Config I) : Config I := (z.1,reverse (mp h F H z.1 i) z.2)

def send (h : Layout D I) (F : FlowData a T) (H : V → Force T)
    (i : V) (z : Config I) : Config I := (z.1,point h F H z.1 i z.2)

lemma back (h : Layout D I) (F : FlowData a T) (H : V → Force T) (i : V) :
    LeftInverse (turn h F H i) (send h F H i) :=
  fun z => Prod.ext rfl (undo (mp h F H z.1 i) _)

lemma again (h : Layout D I) (F : FlowData a T) (H : V → Force T) (i : V) :
    LeftInverse (send h F H i) (turn h F H i) :=
  fun z => Prod.ext rfl (redo (mp h F H z.1 i) _)

lemma turn_m (h : Layout D I) (F : FlowData a T) (H : V → Force T) (i : V) :
    Measurable (turn h F H i) := by
  let e : Config I ≃ Config I := ⟨send h F H i,turn h F H i,back h F H i,again h F H i⟩
  have : StandardBorelSpace RoughPin := inferInstance
  have : StandardBorelSpace PhasePoint := inferInstance
  exact inv_m e (measurable_fst.prodMk ((measurable_pi_apply i).comp (initial_m h F H)))

lemma centred : initial h F H (turn h F H r z) r = z.2 :=
  redo (mp h F H z.1 r) _

lemma bill (h : Layout D I) (F : FlowData a T) (H : V → Force T) (r : V)
    (μ : I → Measure RoughPin) (f : Config I → ℝ≥0∞) (m : Measurable f) :
    integrate μ (fun z => f (turn h F H r z)) = integrate μ f := by
  unfold integrate
  rw [lintegral_prod (fun z => f (turn h F H r z)) (m.comp (turn_m h F H r)).aemeasurable,
    lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact (mp h F H x r).inv.1.lintegral_comp (f:=fun p => f (x,p))
    (m.comp (measurable_const.prodMk measurable_id))

def init (h : Layout D I) (F : FlowData a T) (H : V → Force T)
    (r : V) (z : Config I) := initial h F H (turn h F H r z)

lemma init_m (h : Layout D I) (F : FlowData a T) (H : V → Force T) (r : V) :
    Measurable (init h F H r) :=
  (initial_m h F H).comp (turn_m h F H r)

lemma root : init h F H r z r = z.2 := centred

lemma pin (j : I) :
    orbit F.toDensity (H (h.index j)) (z.1 j).1 (init h F H r z (h.index j)) -
    orbit F.toDensity (H (stem h.tree h.root h.root (h.index j))) (z.1 j).1
      (init h F H r z (stem h.tree h.root h.root (h.index j))) = (z.1 j).2 :=
  relative (p:=(turn h F H r z).2) j

end
end CoulombR12.CycleRotate
