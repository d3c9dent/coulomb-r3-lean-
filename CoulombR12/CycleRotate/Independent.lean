import CoulombR12.CycleRotate.Edge

/-! A ring observable ignores any pin outside its circuit when the free phase lies on the circuit. -/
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

open CycleTrim (localized path probe)
open CycleRate (window)
variable {X Y : Config I}

omit [Fintype V] [Fintype I] in
lemma start (h : Layout D I) (u v : V) : u ∈ path h u v :=
  List.mem_toFinset.mpr (treePath D h.tree u v).start_mem_support

omit [Fintype V] [Fintype I] in
lemma finish (h : Layout D I) (u v : V) : v ∈ path h u v :=
  List.mem_toFinset.mpr (treePath D h.tree u v).end_mem_support

def frame (h : Layout D I) (u v : V) (X : Config I) (s : ℝ) :=
  h.extend u v (fun i => (X.1 i).1) s

lemma dates (l : 2 ≤ D.dist u v) (a : Same h u v X Y) (s : ℝ) :
    skim (roundTrip h.tree u v l).rim (frame h u v X s) =
      skim (roundTrip h.tree u v l).rim (frame h u v Y s) := by
  funext i
  by_cases e : i.val = u
  · simp only [skim,frame,e,h.extend_root]
  obtain ⟨j,d⟩ := (h.reindex u v).surjective ⟨i.val,e⟩
  have t : (h.reindex u v j).val = i.val := congrArg Subtype.val d
  have w : h.edge j ∈ ringOf h.tree s(u,v) := by
    refine (Spread.in_rim (l:=l)).mpr ⟨i.val,i.property,?_⟩
    rw [←t,h.reindex_eq]
  simp only [skim,frame,←t,h.extend_at,a j w]

def watch (h : Layout D I) (F : FlowData a T) (H : V → Force T)
    (u v : V) (l : 2 ≤ D.dist u v) (r : V) (K : Set PhasePoint) (C δ b d : ℝ)
    (X : Config I) :=
  probe h F H u v K (window (roundTrip h.tree u v l) u F C δ b d) b d (turn h F H r X)

lemma watch_m (m : MeasurableSet K) :
    Measurable (uncurry (watch h F H u v l r K C δ b d)) :=
  (CycleTrim.probe_m _ _ _ _ _ _ _ _ _ m CycleRate.window_m).comp
    (((turn_m _ _ _ _).comp measurable_fst).prodMk measurable_snd)

theorem independent (m : r ∈ path h u v) (a : Same h u v X Y) (e : X.2 = Y.2) :
    watch h F H u v l r K C δ b d X = watch h F H u v l r K C δ b d Y := by
  have q : skim (path h u v) (init h F H r X) = skim (path h u v) (init h F H r Y) :=
    funext fun i => fixed m a e i.property
  have L : init h F H r X ∈ localized (path h u v) K ↔
      init h F H r Y ∈ localized (path h u v) K := by
    rw [localized,mem_preimage,mem_preimage,q]
  funext s
  let U := window (roundTrip h.tree u v l) u F C δ b d
  have w : frame h u v X s ∈ U ↔ frame h u v Y s ∈ U := by
    have t := dates l a s
    simp only [U,window,mem_ofPred_eq,t]
    simp only [frame,h.extend_root]
  change (if frame h u v X s ∈ U ∧ init h F H r X ∈ localized (path h u v) K then
    edge F H b d s (init h F H r X) u v else 0) =
      (if frame h u v Y s ∈ U ∧ init h F H r Y ∈ localized (path h u v) K then
        edge F H b d s (init h F H r Y) u v else 0)
  simp only [w,L,edge,fixed (F:=F) (H:=H) m a e (start h u v),
    fixed (F:=F) (H:=H) m a e (finish h u v)]

end
end CoulombR12.CycleRotate
