import CoulombR12.Monitor.Reduction
import CoulombR3.Section3.PlainSelection

/-! Both modes of graph selection at an arbitrary prefix. The distinguished edges are exactly the R12 marks. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Extraction
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
variable {n g k i j m : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I H : Full n}
    {X : Pins.Graphs n} {a₀ s₀ : ℕ → ℝ}
    {E : Sym2 (Fin n) → Set ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size

def times (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (t : ℝ) := fun j => law B u (f j) t

structure Stage (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (D Z t : ℝ) (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) : Prop where
  setup : Graph.Setup P
  date : t ∈ Icc 0 P.t₁
  bound : controlled r B u D Z hn f t

structure Exclusions (B : VlasovBackground) (u : Settings) (t d : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (E : Sym2 (Fin n) → Set ℝ) : Prop where
  upper : ∀ j ∈ (⊤ : SimpleGraph (Fin n)).edgeSet, ∀ v ∉ E j, v ≤ B.T
  meas : ∀ j, MeasurableSet (E j)
  rare : ∀ j ∈ (⊤ : SimpleGraph (Fin n)).edgeSet,
    (times B u f t j).real (E j) ≤ (n:ℝ)^(-d) * (times B u f t j).real univ

def selected (r : Coordinates.Range) (B : VlasovBackground) (u : Settings) (ε D Z t : ℝ)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) :=
  Exterior.Selected r.K r.g r.R r.δ r.α ε u.ζ D Z n (flags B u.ψ f) H
    (sums B u f t) (Graph.stamps B u hn f t)

def aim (r : Coordinates.Range) (B : VlasovBackground) (u : Settings) (D Z t : ℝ)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (k : ℕ) :=
  Pins.Mode r.K k r.R n r.δ r.α ((n:ℝ)^u.ζ) (flags B u.ψ f)
    (sums B u f t) (Graph.price B u D Z hn f t)

def pool (r : Coordinates.Range) (B : VlasovBackground) (u : Settings) (ε D Z t : ℝ)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) :=
  Pins.Witness r.K r.g r.R n r.δ r.α ε D Z (flags B u.ψ f)
    (sums B u f t) (Graph.price B u D Z hn f t)

def target (r : Coordinates.Range) (B : VlasovBackground) (u : Settings) (D Z t : ℝ)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (I : Full n) (a₀ : ℕ → ℝ) :=
  selectionZ (flags B u.ψ f) I r.R a₀ (Graph.price B u D Z hn f t)

theorem ambient (B : VlasovBackground) (ψ : ℝ) (f : Sym2 (Fin n) → LocalEdge P) :
    (flags B ψ f : Set (Sym2 (Fin n))) ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet :=
  fun _ h => by simpa using (Finset.mem_filter.mp h).2.1

theorem certified (h : Stage B u r D Z t hn f)
    (v : H ∈ Pins.underlying (pool r B u ε D Z t hn f I s₀)) :
    selected r B u ε D Z t hn f H := by
  obtain ⟨X,⟨_,rk,sz,extn,_,pos⟩,eq⟩ := (Pins.underlying_iff _ _).mp v
  exact ⟨h.bound,X,eq,pos,rk,sz,extn⟩

end
end CoulombR12.Extraction
