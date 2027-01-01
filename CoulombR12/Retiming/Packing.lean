import CoulombR12.Retiming.Bounds

/-! Discard short paths using marked rows, charging each discarded path to a different vertex. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type u} [Fintype V] [DecidableEq V] {a T C : ℝ} {n : ℕ}
    {b : Frame V a T} {U : Frame.Pulses b C n}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

variable (r : Equivalent U A (Schedule.direct M) p q)
    {Q : Finset (Sym2 V)} {L R : ℝ} {Z : Set PhasePoint}

variable {r k : ℕ} {l : List (Sym2 V)}

def avoid (b : Frame V a T) (S : Finset V) (e : Sym2 V) :=
  ∀ i, b.free e i → i ∉ S

def remaining (b : Frame V a T) (S : Finset V) (Q : Finset (Sym2 V)) :=
  Q.filter (avoid b S)

lemma clean {e : Sym2 V} (m : e ∈ remaining b S Q) : avoid b S e :=
  (Finset.mem_filter.mp m).2

lemma misses (order : l.Pairwise (Tree.before b.G b.tree b.root))
    (hit : ∀ e ∈ l, ¬avoid b S e) : l.length ≤ S.card := by
  induction l generalizing S with
  | nil => simp
  | cons e l ih =>
    have w := hit e List.mem_cons_self
    unfold avoid at w
    push Not at w
    obtain ⟨i,m,p⟩ := w
    obtain ⟨a,c⟩ := List.pairwise_cons.mp order
    have bound : l.length ≤ (S.erase i).card := by
      apply ih c
      intro q t z
      refine hit q (List.mem_cons_of_mem _ t) (fun j g v => z j g ?_)
      have ne : j ≠ i := by
        rintro rfl
        exact a q t _ m.1 _ g.1 (treePath b.G b.tree b.root j).end_mem_support
      exact Finset.mem_erase.mpr ⟨ne,v⟩
    rw [List.length_cons]
    exact (Nat.add_le_add_right bound 1).trans_eq (Finset.card_erase_add_one p)

lemma discard (large : Short.Available b.G b.tree b.root Q (r+k)) (few : S.card ≤ 2*k) :
    Short.Available b.G b.tree b.root (remaining b S Q) r := by
  obtain ⟨L,nd,len,edge,order⟩ := large
  let f : Sym2 V → Bool := fun e => decide (avoid b S e)
  have hit : (L.filter (!f ·)).length ≤ S.card := by
    apply misses (b:=b) (order.sublist (List.filter_sublist ..))
    intro e t
    simpa [f] using (List.mem_filter.mp t).2
  have big : 2*r ≤ (L.filter f).length := by
    have := L.length_eq_length_filter_add f
    omega
  let l := (L.filter f).take (2*r)
  have sub : l.Sublist L := (List.take_sublist ..).trans (List.filter_sublist ..)
  refine ⟨l,nd.sublist sub,by unfold l; rw [List.length_take,min_eq_left big],
    ?_,order.sublist sub⟩
  intro e h
  have a := edge e (sub.subset h)
  exact ⟨Finset.mem_filter.mpr ⟨a.1,of_decide_eq_true (List.mem_filter.mp
    ((List.take_sublist _ _).subset h)).2⟩,a.2⟩

end
end CoulombR12.Retiming
