import CoulombR12.Probe.Long
import CoulombR12.Probe.Short

/-! Uniform direct-hit bound from an actual prefix test, with no lower bound on the translated pin velocity. -/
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
namespace Gate
variable (G : Gate P)

def admitted (X : ℝ → PhasePoint) (x : R3) (Z : ℝ → R3) (D δ p : ℝ) :=
  {l : Launch | ∃ s, G.Prefix X x Z s ∧ l.1 ∈ Icc 0 s ∧
    ‖(origin X x l.1 l.2).2‖ ≤ D ∧
    Jump.direct P Z G.inner l.1 δ p s (origin X x l.1 l.2)}

theorem split (X : ℝ → PhasePoint) (x : R3) (Z : ℝ → R3) (D δ p : ℝ) :
    G.admitted X x Z D δ p ⊆ G.fixedHit X x Z p ∪ soon P X x Z D δ p := by
  rintro l ⟨s,g,h,v,k,t,i,a,b⟩
  by_cases f : G.lag ≤ |t-l.1|
  · exact Or.inl ⟨s,g,h,k,t,i,f,b⟩
  have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl g.member.2
  exact Or.inr ⟨sub h,v,t,⟨sub i,(le_of_not_ge f).trans G.local_lag⟩,a,b⟩

def amount (P : Density T) (D δ p r A : ℝ) := splitCost T r A +
  ENNReal.ofReal (price P D * (p/δ)) * ENNReal.ofReal T

theorem total (m : Continuous X) (x : R3) (y : Continuous Z) (l : Branch.Speed Z T D)
    (dn : 0 ≤ D) (pp : 0 < p) (u : p ≤ δ) (rp : 0 < R)
    (q : 0 < r) (b : p+G.drift ≤ G.radius) :
    Fork.law T R (G.admitted X x Z D δ p) ≤ amount P D δ p r G.level := by
  have := Fork.velocity_finite rp
  have e : Fork.law T R ≤ volume.prod (roughPinVelocityLaw R) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  exact (e _).trans ((measure_mono (G.split X x Z D δ p)).trans
    ((measure_union_le ..).trans
      (add_le_add (G.far m rp q b x Z) (soon_cost P m x y dn l pp u rp))))

end Gate


end
end CoulombR12.Probe
