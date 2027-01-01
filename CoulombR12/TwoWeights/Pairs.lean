import CoulombR12.TwoWeights.Law

/-! The ordered-pair union bound costs exactly d(A) times d(A)-1 indices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoWeights
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁)
open FirstEquality (retained Rest)
open TreeVolume (label Times)
open Specification (probability probabilities omittedIntegral)
open Seeds (graphOf invFactor)
open TwoIntegral (History)
open scoped Interval ContDiff
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ H d μ M Q X δ t : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Specification.Route w U}
    {j : Sym2 (Fin n)} {g : LocalEdge h.P}

def eligible (r : Specification.Route w U) :=
  FirstEquality.omitted r.q ∩ Reduction.edges (graphOf r)

/-- Ordered distinct pairs. They range over all omitted edges of the
internal graph before any of the omitted coordinates are integrated. -/
abbrev Pick (r : Specification.Route w U) := Fin 2 ↪ ↥(eligible r)

def select (b : Pick r) : Fin 2 ↪ omitted r where
  toFun i := ⟨(b i).val,mt (FirstEquality.mem_retained r.q).mpr
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (b i).property).1).2⟩
  inj' _ _ e := b.injective (Subtype.ext (congrArg (fun v : omitted r => v.val) e))

lemma select_mem (b : Pick r) (i : Fin 2) :
    (select b i).val ∈ (graphOf r).edgeSet :=
  (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp (b i).property).2

lemma rank (r : Specification.Route w U) :
    (eligible r).card = graphNullity r.J.coe :=
  Specification.count_inside r.tree r.held r.conn

lemma size (r : Specification.Route w U) :
    Fintype.card (Pick r) = graphNullity r.J.coe * (graphNullity r.J.coe - 1) := by
  rw [Fintype.card_embedding_eq,Fintype.card_coe,rank,Fintype.card_fin]
  simp [Nat.descFactorial_succ,mul_comm]

lemma count (r : Specification.Route w U) : Fintype.card (Pick r) < w.g ^ 2 := by
  have d : graphNullity r.J.coe < w.g := by
    rw [←rank]
    have f := Finset.card_le_card (Finset.inter_subset_left (s₁:=FirstEquality.omitted r.q)
      (s₂:=Reduction.edges (graphOf r)))
    exact f.trans_lt (lt_of_le_of_lt (Nat.le_add_right ..) r.small)
  rw [size,pow_two]
  exact Nat.mul_lt_mul_of_lt_of_lt d ((Nat.sub_le _ _).trans_lt d)

lemma extend (l : 2 ≤ graphNullity r.J.coe) (i : ↥(eligible r)) :
    ∃ b : Pick r, b 0 = i := by
  have l₀ : 1 < (eligible r).card := by rw [rank];omega
  obtain ⟨j,m,t⟩ := Finset.exists_mem_ne l₀ i.val
  let f : Fin 2 → ↥(eligible r) := ![i,⟨j,m⟩]
  have e : i ≠ (⟨j,m⟩ : ↥(eligible r)) := fun h => t (congrArg Subtype.val h.symm)
  have inj : Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [f,e,e.symm]
  exact ⟨⟨f,inj⟩,rfl⟩

end
end CoulombR12.TwoWeights
