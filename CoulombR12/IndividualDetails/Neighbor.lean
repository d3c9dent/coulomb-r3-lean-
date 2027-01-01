import CoulombR12.Passages.Retained
import CoulombR12.PulseDetails.PhysicalPair

/-! The two adjacent-edge maxima include zero, in particular when neither endpoint has another incident edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.IndividualDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages
variable {N k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {B : VlasovBackground} {T Tbar A₀ L Θ R ℓ H M A β W γ ε s t : ℝ} {I : Set ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {D C U z L₁ L₂ : ℝ}

def adjacentPeak (e : LocalEdge P) (T Tbar A₀ : ℝ) :=
  sSup (insert 0 ((fun f : LocalEdge P => (f.omega T Tbar A₀).real univ) '' {f | e.Adj f}))

def adjacentRoot (e : LocalEdge P) (T Tbar A₀ : ℝ) :=
  sSup (insert 0 ((fun f : LocalEdge P =>
    Real.sqrt ((f.omega T Tbar A₀).real univ/P.N)) '' {f | e.Adj f}))

theorem peak_finite (e : LocalEdge P) (T Tbar A₀ : ℝ) :
    (insert 0 ((fun f : LocalEdge P => (f.omega T Tbar A₀).real univ) '' {f | e.Adj f})).Finite :=
  ((Set.toFinite _).image _).insert _

theorem nonnegative (e : LocalEdge P) (T Tbar A₀ : ℝ) : 0 ≤ adjacentPeak e T Tbar A₀ :=
  le_csSup (peak_finite e T Tbar A₀).bddAbove (mem_insert _ _)

theorem below {e f : LocalEdge P} (h : e.Adj f) :
    (f.omega T Tbar A₀).real univ ≤ adjacentPeak e T Tbar A₀ :=
  le_csSup (peak_finite e T Tbar A₀).bddAbove (Or.inr ⟨f,h,rfl⟩)

theorem root (e : LocalEdge P) (T Tbar A₀ : ℝ) :
    adjacentRoot e T Tbar A₀ = Real.sqrt (adjacentPeak e T Tbar A₀/P.N) := by
  let S := insert (0:ℝ) ((fun f : LocalEdge P =>
    Real.sqrt ((f.omega T Tbar A₀).real univ/P.N)) '' {f | e.Adj f})
  have s : S.Finite := ((Set.toFinite _).image _).insert _
  have n : S.Nonempty := ⟨0,Or.inl rfl⟩
  have pn := P.hN
  refine le_antisymm (csSup_le n ?_) ?_
  · rintro x (rfl|⟨f,h,rfl⟩)
    · exact Real.sqrt_nonneg _
    · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (below h) pn.le)
  have p := (peak_finite e T Tbar A₀).isCompact.sSup_mem ⟨0,Or.inl rfl⟩
  change adjacentPeak e T Tbar A₀ = 0 ∨ _ at p
  apply le_csSup s.bddAbove
  rcases p with z|⟨f,h,g⟩
  · rw [z,zero_div,Real.sqrt_zero]
    exact Or.inl rfl
  · rw [←show (f.omega T Tbar A₀).real univ = adjacentPeak e T Tbar A₀ from g]
    exact Or.inr ⟨f,h,rfl⟩

end
end CoulombR12.IndividualDetails
