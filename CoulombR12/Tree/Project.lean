import CoulombR3.Section2.RoughOrderedShort

/-! A path keeps all ancestor pins and all incident pins. A compact restriction can then be projected before each use of the section bound. -/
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
    {ν : V → Measure RoughPin}
    {E E' : Set (V → RoughPin)} {M c : ℝ≥0∞} {e f : Sym2 V} {L : List (Sym2 V)}

def ancestors (U : SimpleGraph V) (ht : U.IsTree) [DecidableRel U.Adj] (root : V) (e : Sym2 V) :=
  {x | ∃ v ∈ chordCycleVerts U ht e, x ∈ (treePath U ht root v).support}

def visible (U : SimpleGraph V) (ht : U.IsTree) [DecidableRel U.Adj] (root : V) (e : Sym2 V) :=
  {x | x ∈ ancestors U ht root e ∨
       ∃ h, treeParent U ht root x h ∈ ancestors U ht root e}

def readPins (I : Set V) (p : V → RoughPin) (x : I) := p x.val

def extend (I : Set V) (E : Set (V → RoughPin)) :=
  (readPins I) ⁻¹' (readPins I '' E)

omit [Fintype V] [DecidableEq V] in
lemma extends_self (I : Set V) : E ⊆ extend I E := fun _ z => ⟨_,z,rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma extend_mono (I : Set V) (z : E ⊆ E') : extend I E ⊆ extend I E' :=
  preimage_mono (image_mono z)

omit [DecidableEq V] in
lemma extend_meas (I : Set V) (z : IsCompact E) : MeasurableSet (extend I E) := by
  have h : Continuous (readPins I) := continuous_pi (fun x => continuous_apply x.val)
  exact ((z.image h).isClosed.preimage h).measurableSet

omit [Fintype V] [DecidableEq V] in
lemma keep {p q : V → RoughPin} {I : Set V} (h : ∀ x ∈ I, p x = q x)
    (t : p ∈ extend I E) : q ∈ extend I E := by
  change readPins I q ∈ readPins I '' E
  rwa [show readPins I q = readPins I p from funext fun x => (h x x.property).symm]

def before (U : SimpleGraph V) (ht : U.IsTree) [DecidableRel U.Adj] (root : V)
    (e f : Sym2 V) := ∀ x ∈ chordCycleVerts U ht e, ∀ v ∈ chordCycleVerts U ht f,
      x ∉ (treePath U ht root v).support

lemma outside (a : before U ht root e f) {x : V} (h : x ∈ visible U ht root f) :
    ¬ roughPathPin U ht root e x := by
  rintro ⟨t,hx,u⟩
  rcases h with ⟨v,hv,g⟩ | ⟨_,v,hv,g⟩
  · exact a x t v hv g
  exact a _ u v hv g

def Sections (U : SimpleGraph V) (ht : U.IsTree) [DecidableRel U.Adj] (root : V)
    (ν : V → Measure RoughPin) (E : Set (V → RoughPin)) (e : Sym2 V) (c : ℝ≥0∞) :=
  let free := roughPathPin U ht root e
  ∀ y, Measure.pi (fun x : Subtype free => ν x)
    (roughPinSection free y (extend (visible U ht root e) E)) ≤ c

lemma Sections.mono (h : Sections U ht root ν E e c) (z : E' ⊆ E) :
    Sections U ht root ν E' e c :=
  fun y => le_trans (measure_mono (preimage_mono (extend_mono _ z))) (h y)

end
end CoulombR12.Tree
