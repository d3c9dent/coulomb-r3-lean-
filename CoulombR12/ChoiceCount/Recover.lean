import CoulombR12.ChoiceCount.Codes

/-! Injectivity for the actual Ticket and Route used in the probability estimates. -/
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

lemma plain_injective : Injective (plain (r:=r) (g:=g) (H:=H)) := by
  intro a b e
  apply Ticket.data_inj
  simp only [plain,Ticket.data,Prod.mk.injEq] at e ⊢
  obtain ⟨hi,hx,hf,hs,hr,hz,hd,hm⟩ := e
  refine ⟨hi,hx,hf,hs,hr,hz,hd,?_⟩
  exact exterior (r:=r) (H:=H) a.length b.length
    (a.eq ▸ a.q.order.π.left) (b.eq ▸ b.q.order.π.left) a.outside b.outside hd hm

lemma specified_injective : Injective (specified (r:=r) (H:=H)) := by
  intro a b e
  apply Specification.Route.data_inj
  simp only [specified,Specification.Route.data,Prod.mk.injEq] at e ⊢
  obtain ⟨⟨hi,hx,hf,hs,hr,hz,hd,hm⟩,hj,hb,mid,ins⟩ := e
  refine ⟨⟨hi,hx,hf,hs,hr,hz,hd,?_⟩,hj,hb,mid,?_⟩
  · exact exterior (r:=r) (H:=H) a.length b.length
      (a.eq ▸ a.q.order.π.left) (b.eq ▸ b.q.order.π.left) a.outside b.outside hd hm
  · exact exterior (r:=r) (H:=H) a.length b.length
      (a.eq ▸ a.q.order.π.right) (b.eq ▸ b.q.order.π.right) a.inward b.inward hd ins

end
end CoulombR12.ChoiceCount
