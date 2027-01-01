import CoulombR12.ChoiceCount.Mask

/-! The ordinary and specified records with indexed synchronization groups. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChoiceCount
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Coordinates Coordinates.Range Coordinates.Replay
open FirstEquality Counting
variable {N n k m g J : ℕ} {H : Full N} {r : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.J

abbrev Plain (r : Coordinates.Range) (H : Full N) :=
  Fin (r.g+1) × H.verts × Set H.edgeSet × Set H.coe.edgeSet ×
    Set H.coe.edgeSet × Set H.verts × Start.Listing H.verts (2*r.g) ×
    (Fin r.J → Option (Action H.verts (2*r.g)))

abbrev Specified (r : Coordinates.Range) (H : Full N) :=
  Plain r H × Set H.verts × Set H.coe.edgeSet × Option (Sym2 H.verts) ×
    (Fin r.J → Option (Action H.verts (2*r.g)))

def plain (a : Ticket r g H) : Plain r H :=
  (⟨a.i,Nat.lt_succ_of_le a.slot⟩,a.x,restrictBits _ a.F,restrictBits _ a.S,
    restrictBits _ a.q.order.R.edgeSet,{x | a.q.order.z x = x},
    serial a.q.deleted _ id,serial a.q.order.π.outside _ (action a.q.deleted _))

def specified (a : Specification.Route r H) : Specified r H :=
  ((⟨a.i,Nat.lt_succ_of_le a.slot⟩,a.ξ.val,restrictBits _ a.F,restrictBits _ a.S,
    restrictBits _ a.q.order.R.edgeSet,{x | a.q.order.z x = x},
    serial a.q.deleted _ id,serial a.q.order.π.outside _ (action a.q.deleted _)),
      a.J.verts,restrictBits H.coe.edgeSet a.J.edgeSet,a.q.order.π.middle,
      serial a.q.order.π.inside _ (action a.q.deleted _))

lemma exterior {L L' : List (Sym2 H.verts)} {s t : List (Move H.verts)}
    (p : L.length ≤ 2*r.g) (q : L'.length ≤ 2*r.g)
    (l : covered s ⊆ L.toFinset) (l' : covered t ⊆ L'.toFinset)
    (h : s.length ≤ r.J) (h' : t.length ≤ r.J)
    (d : serial L (2*r.g) id = serial L' (2*r.g) id)
    (e : serial s r.J (action L (2*r.g)) = serial t r.J (action L' (2*r.g))) :
    serial s r.J (actionCode H) = serial t r.J (actionCode H) := by
  have := serial_inj p q (fun _ _ _ _ e => e) d
  subst L'
  rw [read p l l' h h' e]

end
end CoulombR12.ChoiceCount
