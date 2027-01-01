import CoulombR12.Lag.Integrated

/-! Maximize the minimum edge weight over all the heavy cycles containing a given edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LagDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Sync Repetition
variable {V : Type} [Fintype V] {D : SimpleGraph V} {R k n : ℕ}
    {M A B b ε x : ℝ} {q : Sym2 V → ℝ → ℝ} {h τ s w : Sym2 V → ℝ} {a : Multiplier V}
    {S : Finset (Sym2 V)} {e : Sym2 V}

def candidates (D : SimpleGraph V) (w : Sym2 V → ℝ) (M : ℝ) (e : Sym2 V) :=
  Finset.univ.filter fun S => loopSet (above D w M) S ∧ e ∈ S

def low (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) :=
  if h : S.Nonempty then cycleMinWeight w S h else 0

/-- The actual highest level, with zero outside the set of heavy cyclic edges. -/
def level (D : SimpleGraph V) (w : Sym2 V → ℝ) (M : ℝ) (e : Sym2 V) :=
  if h : (candidates D w M e).Nonempty then
    (candidates D w M e).sup' h (low w) else 0

lemma ne (loop : loopSet D S) : S.Nonempty :=
  Finset.card_pos.mp (by have := loop_card loop; omega)

omit [Fintype V] in
lemma low_eq (w : Sym2 V → ℝ) (p : S.Nonempty) : low w S = cycleMinWeight w S p := by
  simp [low,p]

lemma level_of_loop (loop : loopSet (above D w M) S) (he : e ∈ S) :
    low w S ≤ level D w M e := by
  have h : S ∈ candidates D w M e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,loop,he⟩
  rw [level,dite_eq_left (show (candidates D w M e).Nonempty from ⟨S,h⟩)]
  exact Finset.le_sup' (low w) h

lemma maximizing (he : e ∈ cyclic (above D w M)) :
    ∃ S, loopSet (above D w M) S ∧ e ∈ S ∧ low w S = level D w M e := by
  obtain ⟨T,loop,m⟩ := cyclic_iff.mp he
  have p : (candidates D w M e).Nonempty :=
    ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _,loop,m⟩⟩
  obtain ⟨S,h,eq⟩ := Finset.exists_mem_eq_sup' p (low w)
  obtain ⟨_,L,H⟩ := Finset.mem_filter.mp h
  rw [level,dite_eq_left p]
  exact ⟨S,L,H,eq.symm⟩

lemma floor_lt (loop : loopSet (above D w M) S) : M < low w S := by
  rw [low_eq w (ne loop),cycleMinWeight,Finset.lt_inf'_iff]
  exact (loop_above loop).2

theorem range (he : e ∈ cyclic (above D w M)) :
    M < level D w M e ∧ level D w M e ≤ w e := by
  obtain ⟨S,loop,m,eq⟩ := maximizing he
  rw [←eq]
  refine ⟨floor_lt loop,?_⟩
  rw [low_eq w (ne loop)]
  exact Finset.inf'_le w m

theorem above_level (hx : M ≤ x) (loop : loopSet (above D w x) S) (he : e ∈ S) :
    e ∈ cyclic (above D w M) ∧ x < level D w M e := by
  have le : above D w x ≤ above D w M := fun _ _ h => ⟨h.1,hx.trans_lt h.2⟩
  have l := loop_mono le loop
  exact ⟨cyclic_iff.mpr ⟨S,l,he⟩,(floor_lt loop).trans_le (level_of_loop l he)⟩

end
end CoulombR12.LagDetails
