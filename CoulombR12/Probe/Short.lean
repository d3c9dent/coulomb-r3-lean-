import CoulombR12.Probe.Local

/-! Time-integrated local control applies to an arbitrary subset of launches without measurability of the admitting history. -/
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

def soon (P : Density T) (X : ℝ → PhasePoint) (x : R3) (Z : ℝ → R3) (D δ p : ℝ) :=
  {l : Launch | l.1 ∈ Icc 0 T ∧ young P Z l.1 D δ p (Fork.base X x l.1 + (0,l.2))}

theorem soon_meas (P : Density T) (m : Continuous X) (x : R3) (y : Continuous Z)
    (D δ p : ℝ) : MeasurableSet (soon P X x Z D δ p) := by
  let z := fun l : Launch => Fork.base X x l.1 + ((0,l.2) : PhasePoint)
  have v : Continuous z := ((Fork.base_cont m x).comp continuous_fst).add
    (continuous_const.prodMk continuous_snd)
  let f := fun q : Launch × Icc (0:ℝ) T => |q.2.val-q.1.1|
  have c : Continuous f := ((continuous_subtypeVal.comp continuous_snd).sub continuous_fst.fst).abs
  let S := {q : Launch × Icc (0:ℝ) T | f q ∈ Icc δ (Local.localTime P.M) ∧
    dist (P.move q.1.1 q.2.val (z q.1)).1 (Z q.2.val) ≤ p}
  have j : IsClosed S := (isClosed_Icc.preimage c).inter
    (isClosed_le ((P.move_cont continuous_fst.fst (continuous_subtypeVal.comp continuous_snd)
      (v.comp continuous_fst)).fst.dist (y.comp (continuous_subtypeVal.comp continuous_snd))) continuous_const)
  have e : soon P X x Z D δ p =
      (Prod.fst ⁻¹' Icc 0 T ∩ {l : Launch | ‖(z l).2‖ ≤ D}) ∩ Prod.fst '' S := by
    ext l
    constructor
    · rintro ⟨h,b,t,⟨k,r⟩,a,u⟩
      exact ⟨⟨h,b⟩,(l,⟨t,k⟩),⟨⟨a,r⟩,u⟩,rfl⟩
    rintro ⟨⟨h,b⟩,⟨w,t⟩,⟨⟨a,r⟩,u⟩,rfl⟩
    exact ⟨h,b,t,⟨t.property,r⟩,a,u⟩
  rw [e]
  exact ((measurableSet_Icc.preimage measurable_fst).inter
    (measurableSet_le v.snd.norm.measurable measurable_const)).inter
    (isClosedMap_fst_of_compactSpace _ j).measurableSet

theorem soon_cost (P : Density T) (m : Continuous X) (x : R3) (y : Continuous Z)
    (dn : 0 ≤ D) (l : Branch.Speed Z T D) (pp : 0 < p) (b : p ≤ δ) (rp : 0 < R) :
    (volume.prod (roughPinVelocityLaw R)) (soon P X x Z D δ p) ≤
      ENNReal.ofReal (price P D * (p/δ)) * ENNReal.ofReal T := by
  have := Fork.velocity_finite rp
  rw [show ENNReal.ofReal T = volume (Icc (0:ℝ) T) by rw [Real.volume_Icc,sub_zero] ]
  refine Fork.rows (soon_meas P m x y _ _ _) measurableSet_Icc (fun _ h => h.1) ?_
  intro a ha
  exact (measure_mono (s:=Prod.mk a ⁻¹' soon P X x Z D δ p) (fun _ i => i.2)).trans (local_cost P ha dn l pp b R (Fork.base X x a))


end
end CoulombR12.Probe
