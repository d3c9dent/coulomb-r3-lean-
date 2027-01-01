import CoulombR12.Successive.Singletons

/-! Paired anchors and free roots are fixed as the singleton clocks change. -/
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

variable (pr : Proper q) (h : Ordering.Generated w B A k i hn hc q)
    (mv : Varies q t t') (a₀ : ρ = ρ')
include pr h mv a₀

lemma home_anchor (e : q.z x₀ = x₀) :
    (q.scene i t ρ U Y).L.anchor x₀ = (q.scene i t' ρ' U Y).L.anchor x₀ := by
  have r := (h.record.legal h.sound i t ρ U Y).1.tree
  have r' := (h.record.legal h.sound i t' ρ' U Y).1.tree
  rw [Layout.anchor,Layout.anchor,r.root_time (r.root_iff.mpr e),r'.root_time (r'.root_iff.mpr e)]
  exact congrArg (fun p : H.verts → ℝ => max (p x₀) 0) (anchors pr h mv a₀)

lemma block_anchor (e : q.R.Adj x₀ y₀) :
    (q.scene i t ρ U Y).L.anchor x₀ = (q.scene i t' ρ' U Y).L.anchor x₀ := by
  let c := q.scene i t ρ U Y
  let c' := q.scene i t' ρ' U Y
  have r := (h.record.legal h.sound i t ρ U Y).1.tree
  have r' := (h.record.legal h.sound i t' ρ' U Y).1.tree
  obtain ⟨x,head,rx,_⟩ := r.rooted.entry x₀
  rw [←r.rooted.anchor rx,←r'.rooted.anchor rx]
  cases b : c.L.parent x with
  | none => exact home_anchor pr h mv a₀ (r.root_iff.mp b)
  | some z =>
    have no : ¬q.R.Adj x z := fun a => head z b a.reachable
    have b' : c'.L.parent x = some z := b
    have v : t s(z.val,x.val) = t' s(z.val,x.val) := by
      by_contra p
      have s₁ := mv s(z,x) (r.adj b) p x (Sym2.mem_mk_right ..)
      rcases pair_reach h.sound.mt rx with rfl|m
      · exact s₁ _ e
      exact s₁ _ m
    rw [Layout.anchor,Layout.anchor,r.other b no,r'.other b' no]
    exact congrArg (fun t : ℝ => max t 0) v

end
end CoulombR12.Successive
