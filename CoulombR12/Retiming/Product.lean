import CoulombR12.Retiming.Restore
import CoulombR12.Retiming.Volume
import CoulombR3.Section3.LagChange

/-! Unit-volume change of all block translations for the chosen comparison, without independence of the anchor times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type} [Fintype V] [DecidableEq V] {a T C N : ℝ}
    {b : Frame V a T} {U : Frame.Pulses b C N}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

def FullLaw (M : Finset V) (ν : V → Measure RoughPin) :=
  ∀ i ∈ M, ∃ ρ : Measure ℝ, SigmaFinite ρ ∧ ν i = ρ.prod volume

variable [∀ i, SigmaFinite (ν i)] (law : FullLaw M ν)

def Associated (U : Frame.Pulses b C N) (A B : Schedule M) (ν : V → Measure RoughPin) :=
  ∃ f : (V → RoughPin) ≃ᵐ (V → RoughPin), MeasurePreserving f (Measure.pi ν) (Measure.pi ν) ∧
    ∀ p, Equivalent U A B p (f p)

include d e mem agree law in
lemma first : Associated U A B ν := by
  have f : MeasurePreserving (change U A B x y) (Measure.pi ν) (Measure.pi ν) := by
    refine CoulombR3.Section3.Lag.update_mp (replacement_meas U A B x y) ?_
    intro p
    obtain ⟨ρ,h,eq⟩ := law y mem
    rw [eq]
    exact on_row d e mem A B p ρ
  have m : Measurable (change U B A x y) :=
    measurable_update'.comp (measurable_id.prodMk (replacement_meas U B A x y))
  let z : (V → RoughPin) ≃ᵐ (V → RoughPin) :=
    ⟨⟨change U A B x y,change U B A x y,restore d e mem agree,
      restore d e mem (fun p j e => (agree p j e).symm)⟩,f.measurable,m⟩
  exact ⟨z,f,equivalent d e mem agree⟩

omit [∀ i, SigmaFinite (ν i)] in
lemma Associated.trans (p : Associated U A B ν) (q : Associated U B D ν) :
    Associated U A D ν := by
  obtain ⟨f,m,a⟩ := p
  obtain ⟨g,n,c⟩ := q
  exact ⟨f.trans g,n.comp m,fun v => (a v).trans (c (f v))⟩

include d law in
lemma patch (s : Finset V) (ms : s ⊆ M)
    (eq : ∀ p i, i ∉ s → A.time p i = B.time p i) :
    Associated U A B ν := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have v : A = B := by
      cases A; cases B
      congr
      exact funext fun p => funext fun i => eq p i (Finset.notMem_empty i)
    subst B
    exact ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,fun p =>
      ⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
  | @insert i s hi ih =>
    have a : i ∈ M := ms (Finset.mem_insert_self _ _)
    have e : b.edge (treeParent b.G b.tree b.root i (d.down i a)) i := ⟨_,rfl⟩
    let D := A.splice B i
    have b : ∀ p j, j ≠ i → A.time p j = D.time p j :=
      fun p j h => (update_of_ne h _ _).symm
    refine (first d e a b law).trans (ih (A:=D) ((Finset.subset_insert ..).trans ms) ?_)
    intro p j w
    by_cases u : j = i
    · subst j; exact update_self ..
    exact (b p j u).symm.trans (eq p j (by simp [w,u]))

include d law in
theorem associate (A B : Schedule M) : Associated U A B ν :=
  patch d law M Finset.Subset.rfl (fun p i h => (A.leave p i h).trans (B.leave p i h).symm)

end
end CoulombR12.Retiming
