import CoulombR12.Probe.Gate

/-! At separated lag, the ordinary time remains integrated. The estimate is an outer-measure bound for any projection of admissible histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Probe
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {α : Type*} {Z : ℝ → R3} {K K' : Set PhasePoint}
    {n : ℕ} {L B p₀ p₁ p₂ ρ ε : ℝ} {E : Set Launch} {l : Launch}

theorem origin_eq (X : ℝ → PhasePoint) (x : R3) (a : ℝ) (v : R3) :
    origin X x a v = ((X a).1+x,v+(X a).2) := by
  exact Prod.ext (add_zero _) (add_comm ..)

namespace Gate
variable (G : Gate P)

theorem far (m : Continuous X) (rp : 0 < R) (q : 0 < r) (b : p+G.drift ≤ G.radius)
    (X₀ : R3) (Z : ℝ → R3) :
    (volume.prod (roughPinVelocityLaw R)) (G.fixedHit X X₀ Z p) ≤ splitCost T r G.level := by
  let I := {s : ℝ | G.Prefix X X₀ Z s}
  by_cases h : I.Nonempty
  · have : Nonempty I := h.to_subtype
    obtain ⟨U,k,j⟩ := common Z G.drift (good_compact P G.dn G.radius G.count)
      (fun i : I => i.val) (fun i => i.property.target)
    have cn := (Classical.arbitrary I).property.member
    have v := LaunchTest.last_spec (P:=P) (K:=G.inner) (L:=G.L) (d:=G.lag)
      (D:=G.speed) (n:=G.count) (p:=G.radius) (X:=launchCurve X X₀ m)
      (cn.1.trans cn.2) G.an
    refine LaunchTest.pin_cost G.range rp q k v.2 m.snd.measurable ?_
    rintro ⟨a,w⟩ ⟨s,g,ha,f,t,ht,l,u⟩
    have y := j ⟨s,g⟩ t ht
    have ht' := (Icc_subset_Icc le_rfl g.member.2) ht
    refine ⟨⟨ha.1,ha.2.trans g.member.2⟩,ha.2.trans (G.before m g),
      t,ht',ht',?_,l,?_⟩
    · simp only [origin_eq] at f
      exact f
    simp only [origin_eq] at u
    exact (dist_triangle _ (Z t) _).trans ((add_le_add u y).trans b)
  have e : G.fixedHit X X₀ Z p = ∅ := eq_empty_of_forall_notMem
    (fun _ v => h ⟨v.choose,v.choose_spec.1⟩)
  rw [e,measure_empty]
  exact bot_le

end Gate


end
end CoulombR12.Probe
