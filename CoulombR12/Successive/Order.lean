import CoulombR12.Successive.Clean

/-! Choose a valid order whose locks do not involve extraneous singleton edges. -/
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
variable {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {q : Order H} {q₀ : Branch H} {m : Coordinates.Range.Mode H}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {β : ℝ}

def normalized (q : Order H) : Order H :=
  ⟨⟨q.π.outside.map (clear q.R),q.π.middle,q.π.inside.map (clear q.R)⟩,q.R,q.z⟩

def orderly (q : Branch H) : Branch H := ⟨normalized q.order,q.deleted⟩

def Proper (q : Order H) :=
  ∀ e g, Move.ordinary e (some g) ∈ q.moves → ¬FreeAt q.R e g

theorem proper (q : Order H) : Proper (normalized q) := by
  intro e g h
  apply remains (l:=q.moves)
  rw [Order.moves,List.map_append]
  exact h

lemma out (q : Order H) : covered (normalized q).π.outside = covered q.π.outside :=
  stable q.R _
lemma core (q : Order H) : (normalized q).π.core = q.π.core := by
  simp only [normalized,Plan.core,stable]
lemma omitted (q : Order H) : (normalized q).π.omitted = q.π.omitted := by
  rw [Plan.omitted,out,core]; rfl
lemma forest (q : Order H) : (normalized q).forest = q.forest := by
  rw [Order.forest,Plan.tree,omitted]; rfl
lemma blank (q : Order H) : (normalized q).blank = q.blank := by
  rw [Order.blank,forest]; rfl
lemma count (q : Order H) : (normalized q).π.count = q.π.count := by
  simp only [normalized,Plan.count,List.length_map]

lemma generated (g : Ordering.Generated w B A k i hn hc q) :
    Ordering.Generated w B A k i hn hc (normalized q) := by
  refine ⟨⟨?_,?_,?_,g.sound.mt,⟨?_,?_,?_,?_,?_⟩⟩,g.pairs,⟨?_,?_⟩⟩
  · rw [forest]; exact g.sound.ac
  · rw [forest]; exact g.sound.assign
  · rw [forest]; exact g.sound.sub
  · rw [omitted]; exact g.sound.drop.reg
  · intro e h
    change e ∉ covered (q.π.inside.map (clear q.R))
    rw [stable]
    exact g.sound.drop.pre e h
  · rw [omitted]; exact g.sound.drop.sub
  · rw [omitted]; exact g.sound.drop.size
  · rw [count]; exact g.sound.drop.len
  · rw [blank,forest,core]
    simp only [normalized,List.length_map]
    exact manual g.record.outer
  rw [blank,forest,count]
  simp only [normalized,List.length_map]
  exact manual g.record.inner

lemma result (g : Ordering.Result w B A k i hn hc m q₀) :
    Ordering.Result w B A k i hn hc m (orderly q₀) := by
  refine ⟨generated g.gen,g.choice,g.nd,(omitted q₀.order).trans g.eq,g.tree,?_⟩
  cases m with
  | plain =>
    have b : q₀.order.π.inside = [] := g.info
    simp only [Ordering.Honors,orderly,normalized,b,List.map_nil]
  | specified J o p =>
    simp only [Ordering.Honors,orderly,out,core,forest]
    obtain ⟨X,Y,h₀,h₁,h₂,a,b,c,k⟩ := g.info
    refine ⟨X,Y,h₀,h₁,h₂,a,b,?_,k⟩
    rw [forest]
    exact c

theorem choose (a : Ordering.Assets w B A β k i H hn hc) (m : Coordinates.Range.Mode H)
    (h : Ordering.Permit w B A β k hn hc m) :
    ∃ q : Branch H, Ordering.Result w B A k i hn hc m q ∧ Proper q.order := by
  obtain ⟨q,g⟩ := a.result m h
  exact ⟨orderly q,result g,proper q.order⟩

end
end CoulombR12.Successive
