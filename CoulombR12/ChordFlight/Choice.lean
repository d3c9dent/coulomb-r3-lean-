import CoulombR12.ChordFlight.Avoid

/-! An oriented chord admits two successive translations, two independent branches, or a triangle at the fixed pair. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Restoration (R Rp err distE)
open Restore (untouched Actual restFee)
open VelocityPath (Smooth errorFee gap)
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}

open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}

def Line (h : Anchor.Mount a₀) (x y : a₀.J.verts) :=
  h.free x ∧ h.free (h.pred x) ∧ Quiet h {x,h.pred x} y ∧
    Quiet h {x,h.pred x} (h.pred (h.pred x))

def Split (h : Anchor.Mount a₀) (x y : a₀.J.verts) :=
  h.free x ∧ h.free y ∧ Quiet h {x,y} (h.pred x) ∧ Quiet h {x,y} (h.pred y)

def Angle (h : Anchor.Mount a₀) (x y : a₀.J.verts) :=
  h.free x ∧ ¬h.free y ∧ ¬h.free (h.pred x) ∧ h.pred x ≠ y

def Select (h : Anchor.Mount a₀) (x y : a₀.J.verts) :=
  Line h x y ∨ Split h x y ∨ Angle h x y

lemma above (f : h.free x₀) (a : depth h x₀ ≤ depth h y₀) :
    Quiet h {x₀,y₀} (h.pred x₀) := by
  have t := down f
  have b (i) (u : i ∈ ({x₀,y₀} : Set a₀.J.verts)) : depth h (h.pred x₀) < depth h i := by
    simp only [mem_insert_iff,mem_singleton_iff] at u
    rcases u with rfl|rfl
    · exact t
    exact t.trans_le a
  exact low (fun i m => (b i m).le) (fun g => lt_irrefl _ (b _ g))

lemma choose (e : loose a₀ (x₀,y₀)) (f : h.free x₀)
    (m : depth h y₀ ≤ depth h x₀ ∨ ¬h.free y₀) : Select h x₀ y₀ := by
  have ne : x₀ ≠ y₀ := e.1.ne
  have no : h.pred x₀ ≠ y₀ := by
    intro z
    exact e.2 (z ▸ (spoke_adj f).2)
  have p := down f
  have a (u : h.free (h.pred x₀)) (v : Quiet h {x₀,h.pred x₀} y₀) : Select h x₀ y₀ := by
    refine .inl ⟨f,u,v,?_⟩
    rw [Set.pair_comm]
    exact above u p.le
  by_cases b : h.free y₀
  · have d := m.resolve_right (not_not.mpr b)
    have q : Quiet h {x₀,y₀} (h.pred y₀) := Set.pair_comm .. ▸ above b d
    rcases le_or_gt (depth h x₀) (depth h y₀) with t|t
    · exact .inr (.inl ⟨f,b,above f t,q⟩)
    by_cases i : h.free (h.pred x₀)
    · apply a i
      have c : depth h (h.pred x₀) + 1 = depth h x₀ := h.below x₀ f.1
      apply low
      · simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
        exact ⟨d,by omega⟩
      simp [ne.symm,no.symm]
    exact .inr (.inl ⟨f,b,ends i,q⟩)
  by_cases i : h.free (h.pred x₀)
  · exact a i (ends b)
  exact .inr (.inr ⟨f,b,i,no⟩)

lemma reverse (e : loose a₀ (x₀,y₀)) : loose a₀ (y₀,x₀) := ⟨e.1.symm,fun u => e.2 u.symm⟩

lemma orient (h : Anchor.Mount a₀) (e : loose a₀ (x₀,y₀)) :
    Select h x₀ y₀ ∨ Select h y₀ x₀ := by
  by_cases a : h.free x₀
  · by_cases b : h.free y₀
    · rcases le_total (depth h y₀) (depth h x₀) with u|u
      · exact .inl (choose e a (.inl u))
      exact .inr (choose (reverse e) b (.inl u))
    exact .inl (choose e a (.inr b))
  by_cases b : h.free y₀
  · exact .inr (choose (reverse e) b (.inr a))
  have u := h.layout.edge_mem h.slot
  rw [h.names] at u
  have v := (show (twig a₀.q a₀.J).Adj h.left h.right from u).2
  have ne : x₀ ≠ y₀ := e.1.ne
  unfold Anchor.Frame.free at a b
  push Not at a b
  apply False.elim
  apply e.2
  change a₀.q.tree.Adj x₀.val y₀.val
  by_cases g : x₀ = h.left
  · rw [g,b (fun i => ne (g.trans i.symm))]
    exact v
  have i : y₀ = h.left := by by_contra p;exact ne ((a g).trans (b p).symm)
  rw [a g,i]
  exact v.symm

end
end CoulombR12.ChordFlight
