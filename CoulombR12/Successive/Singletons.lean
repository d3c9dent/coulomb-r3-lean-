import CoulombR12.Successive.Order

/-! A varying separate mark cannot be a root lock. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Successive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 Coordinates Coordinates.Replay Reduction.Blocks
open Coordinates.Range (Order Branch)
variable {n k i j : ℕ} {H : Full n}
    {V : Set (Fin n)} {M : SimpleGraph V} {L L' : Layout V} {d : V → ℕ}
    {a b x y : V} {e g : Sym2 V} {Z : Finset (Sym2 V)} {rates : Replay.Rates V}
    {s : Replay.Move V} {l : List (Replay.Move V)}

open Passages Sync
open PinMoment (pin)
variable {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {q : Order H} {q₀ : Branch H} {m : Coordinates.Range.Mode H}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {β : ℝ}

variable {t t' : Pins.Times n} {ρ ρ' : H.verts → ℝ}
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)}
    {x₀ y₀ : H.verts} {e₁ g₁ : Sym2 H.verts}

def Singletons (M : SimpleGraph V) (g : Sym2 V) :=
  ∀ x ∈ g, ∀ y, ¬M.Adj x y

lemma different (w : Singletons M g) (n : e ≠ g) (nd : ¬g.IsDiag) : FreeAt M e g := by
  induction g using Sym2.inductionOn with
  | _ a b =>
    by_cases p : a ∈ e
    · refine ⟨b,a,Sym2.eq_swap,?_,w _ (Sym2.mem_mk_right ..)⟩
      intro u
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [Sym2.mem_iff] at p u
        have ne : a ≠ b := by simpa using nd
        apply n
        rw [Sym2.eq_iff]
        grind
    exact ⟨a,b,rfl,p,w _ (Sym2.mem_mk_left ..)⟩

lemma forbidden (pr : Proper q) (g : Ordering.Generated w B A k i hn hc q)
    (eq : lock q.blank q.R q.moves x₀ = some g₁) : ¬Singletons q.R g₁ := by
  intro m
  have aux : Need q.blank q.R q.moves x₀ g₁ := by
    unfold lock at eq
    split at eq
    next a => exact Option.some.inj eq ▸ a.choose_spec
    contradiction
  obtain ⟨⟨e,h⟩,x,y,rfl,b,_⟩ := aux
  have j : e ∈ q.π.omitted := by
    have c := hit_covered h (show e ∈ (Move.ordinary e (some s(x,y))).edges from
      Finset.mem_singleton_self e)
    rw [Order.moves,covered_append] at c
    exact (Finset.mem_union.mp c).elim (fun v => q.π.left v) (fun v => q.π.right v)
  have u := g.sound.blank.adj b
  apply pr _ _ h
  refine different m ?_ (by simpa using u.ne)
  intro a
  have k : s(x,y) ∈ q.forest.edgeSet := u
  rw [Order.forest,Plan.tree,edgeSet_deleteEdges] at k
  exact k.2 (a ▸ j)

def Varies (q : Order H) (t t' : Pins.Times n) :=
  ∀ e ∈ q.forest.edgeSet, t (embedEdge H e) ≠ t' (embedEdge H e) → Singletons q.R e

lemma anchors (pr : Proper q) (g : Ordering.Generated w B A k i hn hc q)
    (mv : Varies q t t') (a : ρ = ρ') : q.anchors t ρ = q.anchors t' ρ' := by
  subst ρ'
  funext x
  unfold Order.anchors setRoot
  cases eq : lock q.blank q.R q.moves x with
  | none => rfl
  | some e =>
    have z : t (embedEdge H e) = t' (embedEdge H e) := by
      by_contra p
      obtain ⟨x,y,rfl,j⟩ := g.record.full.edge eq
      exact forbidden pr g eq (mv s(x,y) (g.sound.blank.adj j) p)
    change pin (t (embedEdge H e)) = pin (t' (embedEdge H e))
    rw [z]

end
end CoulombR12.Successive
