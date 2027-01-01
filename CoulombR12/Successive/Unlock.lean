import CoulombR12.Cuts.Theorem

/-! Remove a clock lock at an isolated endpoint by changing only its auxiliary clock. -/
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

def FreeAt (M : SimpleGraph V) (e g : Sym2 V) :=
  ∃ a b, s(a,b) = g ∧ a ∉ e ∧ ∀ u, ¬M.Adj a u

def reset (L : Layout V) (a b : V) : Layout V :=
  ⟨L.parent,fun x => if x = a then L.clock b else L.clock x⟩

lemma reset_other (ne : x ≠ a) : (reset L a b).anchor x = L.anchor x := by
  simp [Layout.anchor,reset,ne]

lemma reset_rooted (u : L.Rooted M d) (off : ∀ z, ¬M.Adj a z) (b : V) :
    (reset L a b).Rooted M d := by
  refine ⟨u.ord,u.mt,fun _ _ h => u.joins h,?_⟩
  intro x y h
  have l : x ≠ a := fun e => off y (e ▸ h)
  have r : y ≠ a := fun e => off x (e ▸ h.symm)
  rw [reset_other l,reset_other r,u.same h]

lemma reset_agree (L : Layout V) (a b : V) : Agree (reset L a b) (some s(a,b)) := by
  intro i j m
  rcases Sym2.eq_iff.mp (Option.some.inj m) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [reset,Layout.anchor]

lemma keep_closed {S : Set V} (eq : L'.parent = L.parent) (h : Coordinates.Closed L' M S) :
    Coordinates.Closed L M S := by
  exact ⟨h.blocks,fun _ _ p => h.parent (eq.symm ▸ p)⟩

lemma keep_stops (u : L.Rooted M d) (eq : L'.parent = L.parent) (a₀ : L'.anchor x = L.anchor x)
    (b₀ : L'.anchor y = L.anchor y) (m : Coordinates.Stops L' M x y) :
    Coordinates.Stops L M x y := by
  rcases m with ⟨B,h,o,c⟩|⟨v,w,h,k,t,e⟩
  · exact Or.inl ⟨B,keep_closed eq h,o,c⟩
  have z := a₀.symm.trans (e.trans b₀)
  refine Or.inr ⟨v,w,h,k,?_,z⟩
  rcases t with ⟨p,_⟩|⟨p,_⟩
  · exact Or.inl ⟨by rwa [eq] at p,(u.anchor h).symm⟩
  exact Or.inr ⟨by rwa [eq] at p,(u.anchor k).symm.trans z.symm⟩

lemma drop_lock (h : Approve L M rates i Z (.ordinary e (some g))) (m : FreeAt M e g) :
    Approve L M rates i Z (.ordinary e none) := by
  obtain ⟨a,b,rfl,p,off⟩ := m
  refine ⟨?_,fun _ _ eq => by cases eq⟩
  intro d J eq r
  have q := h.apply (reset J a b) eq (reset_rooted r off b)
  obtain ⟨x,y⟩ := q
  obtain ⟨⟨B,hB,gB,bB⟩,k⟩ := y (reset_agree J a b)
  refine ⟨x,fun _ => ⟨⟨B,keep_closed (L':=reset J a b) rfl hB,gB,bB⟩,?_⟩⟩
  intro v w e'
  have l : v ≠ a := by rintro rfl; exact p (e' ▸ Sym2.mem_mk_left ..)
  have u : w ≠ a := by rintro rfl; exact p (e' ▸ Sym2.mem_mk_right ..)
  exact keep_stops (L':=reset J a b) r rfl (reset_other l) (reset_other u) (k v w e')

end
end CoulombR12.Successive
