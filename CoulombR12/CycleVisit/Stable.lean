import CoulombR12.CycleVisit.Live
import CoulombR12.CycleVisit.Drift

/-! Moving only the omitted date by half a lower span retains the required diameter. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleVisit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag CycleLocal Returns
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleLong (trueTime)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d J E s t p q u v : ℝ} {P : V → PhasePoint}
  {F : FlowData a T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}
  {Z Z' : PhasePoint} {h : Layout D I} {i j : V} {Y : Config I}

variable {l : 2 ≤ D.dist i j}

lemma Live.stable (h₀ : Live h Y i j l a T s δ) (m : t ∈ Icc (-a) T)
    (g : 6 ≤ C) (r : 0 < δ) (e : |t-s| ≤ δ/2)
    (k : CycleRate.short F C δ ∨ trueTime p q t) :
    frame h Y i j t ∈ CycleRate.window (roundTrip h.tree i j l) i F C δ p q := by
  have same (b : V) (nb : b ≠ i) : frame h Y i j t b = frame h Y i j s b := by
    simp only [frame,Layout.extend,dite_eq_left nb]
  have ok (b : V) : frame h Y i j t b ∈ Icc (-a) T ∧
      |frame h Y i j t b - frame h Y i j s b| ≤ δ/2 := by
    by_cases a : b = i
    · subst b; simpa only [frame,h.extend_root] using And.intro m e
    rw [same b a,sub_self,abs_zero]
    exact ⟨h₀.all _,by linarith⟩
  have both (x y : (roundTrip h.tree i j l).rim) :
      |frame h Y i j t x-frame h Y i j t y| ≤ |frame h Y i j s x-frame h Y i j s y|+δ ∧
      |frame h Y i j s x-frame h Y i j s y| ≤ |frame h Y i j t x-frame h Y i j t y|+δ := by
    have a := abs_le.mp (ok x).2
    have b := abs_le.mp (ok y).2
    constructor
    · rw [abs_le]; constructor <;> linarith [le_abs_self (frame h Y i j s x-frame h Y i j s y),
        neg_le_abs (frame h Y i j s x-frame h Y i j s y)]
    rw [abs_le]; constructor <;> linarith [le_abs_self (frame h Y i j t x-frame h Y i j t y),
      neg_le_abs (frame h Y i j t x-frame h Y i j t y)]
  refine ⟨(ok i).1,⟨fun b => (ok b).1,?_,?_⟩,?_⟩
  · intro x y
    exact (both x y).1.trans (by nlinarith [h₀.high x y])
  · obtain ⟨x,y,f⟩ := h₀.low
    refine ⟨x,y,?_⟩
    unfold skim
    linarith [(both x y).2]
  simpa only [frame,h.extend_root] using k

lemma one_side (m : s ∈ Icc (-a) T) (p : 0 ≤ x) (b : 2*x ≤ T - -a) :
    ∃ u, ∀ t ∈ Icc u (u+x), t ∈ Icc (-a) T ∧ |t-s| ≤ x := by
  rcases le_or_gt (s+x) T with h|h
  · refine ⟨s,fun t l => ?_⟩
    exact ⟨⟨m.1.trans l.1,l.2.trans h⟩,abs_le.mpr (by constructor <;> linarith [l.1,l.2])⟩
  refine ⟨s-x,fun t l => ?_⟩
  exact ⟨⟨by linarith [l.1],by linarith [m.2,l.2]⟩,
    abs_le.mpr (by constructor <;> linarith [l.1,l.2])⟩

end
end CoulombR12.CycleVisit
