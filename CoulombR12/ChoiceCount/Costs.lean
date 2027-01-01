import CoulombR12.ChoiceCount.Recover
import CoulombR12.ChoiceCount.Size

/-! At most four or six binary choices per edge, with polynomial overhead. -/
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

set_option synthInstance.maxSize 1024

def row (r : Coordinates.Range) := (1+(2+2^(2*r.g))+1)^r.J
def plainCoeff (r : Coordinates.Range) := (r.g+1)*(2*(2^(2*r.g)*row r))
def plainDegree (r : Coordinates.Range) := 1+(2*(2*r.g)+4*r.J)
def specCoeff (r : Coordinates.Range) := plainCoeff r * (2*(2*row r))
def specDegree (r : Coordinates.Range) := plainDegree r + (2+4*r.J)

lemma rows (h : Fintype.card H.verts ≤ k+1) :
    SizeAt k (row r) (4*r.J) 0 (Fin r.J → Option (Action H.verts (2*r.g))) := by
  have x := SizeAt.edges h
  exact (x.plus ((x.prod x.opt).plus (SizeAt.fixed (2*r.g)))).opt.vec _

lemma plain_codes (h : Fintype.card H.verts ≤ k+1) (e : H.edgeSet.ncard = k) :
    SizeAt k (plainCoeff r) (plainDegree r) 4 (Plain r H) := by
  have a : Fintype.card H.edgeSet ≤ k := by rw [Set.fintypeCard_eq_ncard,e]
  have b : Fintype.card H.coe.edgeSet ≤ k := by rw [Set.fintypeCard_eq_ncard,coe_edgeSet_ncard,e]
  have y := SizeAt.bits b
  have z := (SizeAt.fin (k:=k) (r.g+1)).prod ((SizeAt.nodes h).prod
    ((SizeAt.bits a).prod (y.prod (y.prod ((SizeAt.roots h).prod
      (((SizeAt.edges h).opt.vec (2*r.g)).prod (rows (r:=r) h)))))))
  simpa only [Plain,Start.Listing,plainCoeff,plainDegree,one_mul,zero_add,add_zero] using z

lemma specified_codes (h : Fintype.card H.verts ≤ k+1) (e : H.edgeSet.ncard = k) :
    SizeAt k (specCoeff r) (specDegree r) 6 (Specified r H) := by
  have b : Fintype.card H.coe.edgeSet ≤ k := by rw [Set.fintypeCard_eq_ncard,coe_edgeSet_ncard,e]
  have z := (plain_codes (r:=r) h e).prod ((SizeAt.roots h).prod
    ((SizeAt.bits b).prod ((SizeAt.edges h).opt.prod (rows (r:=r) h))))
  simpa only [Specified,specCoeff,specDegree,one_mul,zero_add,add_zero] using z

lemma tree_size {q : Branch H} (span : q.tree ≤ H.coe) (tree : q.tree.IsTree) :
    Fintype.card H.verts ≤ H.edgeSet.ncard+1 := by
  have a := (size_tree tree).1
  rw [← Set.fintypeCard_eq_ncard] at a
  have b := size_split span tree
  omega

theorem tickets (r : Coordinates.Range) (g : ℕ) (H : Full N) :
    SizeAt H.edgeSet.ncard (plainCoeff r) (plainDegree r) 4 (Ticket r g H) := by
  rcases isEmpty_or_nonempty (Ticket r g H) with h|a
  · simp [SizeAt]
  exact (Fintype.card_le_of_injective _ plain_injective).trans
    (plain_codes (tree_size a.some.span a.some.tree) rfl)

theorem routes (r : Coordinates.Range) (H : Full N) :
    SizeAt H.edgeSet.ncard (specCoeff r) (specDegree r) 6 (Specification.Route r H) := by
  rcases isEmpty_or_nonempty (Specification.Route r H) with h|a
  · simp [SizeAt]
  exact (Fintype.card_le_of_injective _ specified_injective).trans
    (specified_codes (tree_size a.some.span a.some.tree) rfl)

end
end CoulombR12.ChoiceCount
