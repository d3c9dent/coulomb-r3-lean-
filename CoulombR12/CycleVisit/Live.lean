import CoulombR12.CycleVisit.Gain
import CoulombR3.Section3.SpreadAssign

/-! Read the fundamental cycle time diameter in the actual reoriented edge coordinates. -/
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

def frame (h : Layout D I) (Y : Config I) (i j : V) (t : ℝ) :=
  h.extend i j (fun z => (Y.1 z).1) t

structure Live (h : Layout D I) (Y : Config I) (i j : V) (l : 2 ≤ D.dist i j)
    (a T s δ : ℝ) : Prop where
  all : ∀ b, frame h Y i j s b ∈ Icc (-a) T
  low : ∃ x y : (roundTrip h.tree i j l).rim,
    2*δ ≤ |frame h Y i j s x - frame h Y i j s y|
  high : ∀ x y : (roundTrip h.tree i j l).rim,
    |frame h Y i j s x - frame h Y i j s y| ≤ 4*δ

open Spread (width ringOf self_mem in_rim line exceeds)

lemma assigned (l : 2 ≤ D.dist i j) {t₀ : Sym2 V → ℝ}
    (e : ∀ z, (Y.1 z).1 = t₀ (h.edge z))
    (t : ∀ z, (Y.1 z).1 ∈ Icc (-a) T) (m : t₀ s(i,j) ∈ Icc (-a) T)
    (x : 2*δ ≤ width h.tree t₀ s(i,j)) (y : width h.tree t₀ s(i,j) ≤ 4*δ) :
    Live h Y i j l a T (t₀ s(i,j)) δ := by
  have ln := Layout.at_line (h:=h) e i j
  have z : (ringOf h.tree s(i,j)).Nonempty := ⟨_,self_mem ..⟩
  constructor
  · intro b
    unfold frame Layout.extend
    split
    · exact t _
    exact m
  · obtain ⟨b,m,b₁⟩ := Finset.exists_mem_eq_sup' z t₀
    obtain ⟨f,n,g⟩ := Finset.exists_mem_eq_inf' z t₀
    obtain ⟨w,k,rfl⟩ := (in_rim (l:=l)).mp m
    obtain ⟨w',k',rfl⟩ := (in_rim (l:=l)).mp n
    refine ⟨⟨w,k⟩,⟨w',k'⟩,?_⟩
    change 2*δ ≤ |h.series i j Y (t₀ s(i,j)) w - h.series i j Y (t₀ s(i,j)) w'|
    rw [ln,ln]
    unfold Spread.width Spread.rightTime Spread.leftTime at x
    rw [b₁,g] at x
    exact x.trans (le_abs_self _)
  intro u v
  change |h.series i j Y (t₀ s(i,j)) u - h.series i j Y (t₀ s(i,j)) v| ≤ _
  rw [ln,ln]
  exact (exceeds ((in_rim (l:=l)).mpr ⟨_,u.2,rfl⟩)
    ((in_rim (l:=l)).mpr ⟨_,v.2,rfl⟩)).trans y

variable {l : 2 ≤ D.dist i j}

lemma Live.mem (h₀ : Live h Y i j l a T s δ) : s ∈ Icc (-a) T := by
  simpa only [frame,h.extend_root] using h₀.all i

lemma Live.size (h₀ : Live h Y i j l a T s δ) : 2*δ ≤ T - -a := by
  obtain ⟨u,v,b⟩ := h₀.low
  exact b.trans (abs_le.mpr (by constructor <;>
    linarith [(h₀.all u).1,(h₀.all u).2,(h₀.all v).1,(h₀.all v).2]))

end
end CoulombR12.CycleVisit
