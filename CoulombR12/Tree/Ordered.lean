import Mathlib.MeasureTheory.Measure.Regular
import CoulombR12.Tree.Project

/-! Multiply conditional bounds on the projected events even when the original set is merely Borel. No independence of stopped trajectories is assumed. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Tree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]
    {U : SimpleGraph V} {ht : U.IsTree} [DecidableRel U.Adj] {root : V}
    {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)]
    {E E' : Set (V → RoughPin)} {M c : ℝ≥0∞} {e f : Sym2 V} {L : List (Sym2 V)}

theorem cost_compact (o : L.Pairwise (before U ht root)) (a : IsCompact E)
    (hc : c ≠ ⊤) (hM : 1 ≤ M)
    (hν : ∀ x, ν x univ ≤ M) (h : ∀ e ∈ L, Sections U ht root ν E e c) :
    Measure.pi ν (⋂ e ∈ L, extend (visible U ht root e) E) ≤
      c ^ L.length * M ^ Fintype.card V := by
  induction L generalizing ν with
  | nil =>
    simp only [List.not_mem_nil,iInter_of_empty,iInter_univ,List.length_nil,pow_zero,one_mul]
    refine (measure_mono (subset_univ _)).trans ?_
    rw [Measure.pi_univ]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun x _ => hν x)
  | cons e L ih =>
    obtain ⟨he,hl⟩ := List.pairwise_cons.mp o
    let free := roughPathPin U ht root e
    let μ (x : V) := if free x then Measure.dirac (0 : RoughPin) else ν x
    have : ∀ x, IsFiniteMeasure (μ x) := fun x => by unfold μ; split <;> infer_instance
    have hμ x : μ x univ ≤ M := by
      unfold μ
      split
      · simpa using hM
      · exact hν x
    have rest (f : Sym2 V) (hf : f ∈ L) : Sections U ht root μ E f c := by
      have eq : (fun x : Subtype (roughPathPin U ht root f) => μ x) = fun x => ν x.val := by
        funext x
        exact ite_eq_right (outside (he f hf) (.inl ⟨x.val,x.property.1,
          (treePath U ht root x.val).end_mem_support⟩))
      intro y
      rw [eq]
      exact h f (List.mem_cons_of_mem _ hf) y
    let test := fun e => extend (visible U ht root e) E
    have retained (p q : V → RoughPin) (z : ∀ x, ¬ free x → p x = q x)
        (hp : p ∈ ⋂ f ∈ L, test f) : q ∈ ⋂ f ∈ L, test f :=
      mem_iInter₂.mpr fun f hL => keep (fun x hx => z x (outside (he f hL) hx))
        (mem_iInter₂.mp hp f hL)
    have meas : MeasurableSet (⋂ f ∈ L, test f) :=
      MeasurableSet.biInter (Set.to_countable {f | f ∈ L}) (fun f _ => extend_meas _ a)
    rw [show (⋂ f ∈ e::L, test f) = test e ∩ ⋂ f ∈ L, test f by ext p; simp]
    refine (rough_remove_block ν free (extend_meas _ a) meas retained c hc (h e (by simp))).trans ?_
    rw [List.length_cons,pow_succ',mul_assoc]
    exact mul_le_mul' le_rfl (ih hl hμ rest)

theorem ordered (o : L.Pairwise (before U ht root)) (a : MeasurableSet E)
    (hc : c ≠ ⊤) (hM : 1 ≤ M)
    (hν : ∀ x, ν x univ ≤ M) (h : ∀ e ∈ L, Sections U ht root ν E e c) :
    Measure.pi ν E ≤ c ^ L.length * M ^ Fintype.card V := by
  have : IsFiniteMeasure (Measure.pi ν) := by infer_instance
  have : BorelSpace (V → RoughPin) := by infer_instance
  have : TopologicalSpace.PseudoMetrizableSpace (V → RoughPin) := by infer_instance
  have : SigmaCompactSpace (V → RoughPin) := by infer_instance
  rw [a.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun k => iSup_le fun b => ?_
  exact (measure_mono (subset_iInter₂ fun f _ => extends_self _)).trans
    (cost_compact o b hc hM hν (fun f t => (h f t).mono k))

end
end CoulombR12.Tree
