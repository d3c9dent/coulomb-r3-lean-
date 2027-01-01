import CoulombR12.Fork.Critical

/-! On the complement, fix the observation time and all the second launch variables before integrating the first velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}
variable {S : Set Timed}

lemma regular_bound (ha : a ∈ Icc 0 T) (pp : 0 < p) (rn : 0 ≤ R) (dp : 0 < δ) (du : δ ≤ 1)
    (m : MeasurableSet S) (e : ∀ z ∈ S, aims P X Y x y R p r a z)
    (b : ∀ z ∈ S, z.1 ∉ critical (cut P X x ha) (2*δ)) :
    volume S ≤ ENNReal.ofReal (price (remainder P) R * p^3 / δ^6) *
      ENNReal.ofReal (T*(T*size R)) := by
  let f := fun z : (ℝ × Launch) × R3 => ((z.1.1,z.2),z.1.2)
  have h : MeasurePreserving f volume volume := swap_inside
  have tn := ha.1.trans ha.2
  have i : volume (Icc (0:ℝ) T ×ˢ window T R) = ENNReal.ofReal (T*(T*size R)) := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,sub_zero,win_cost tn rn,
      ← ENNReal.ofReal_mul tn]
  rw [← h.measure_preimage m.nullMeasurableSet,← i,Measure.volume_eq_prod]
  refine rows (h.measurable m) (measurableSet_Icc.prod (win_meas T R)) ?_ ?_
  · intro z v
    have k := e (f z) v
    exact ⟨k.2.2,k.2.1.1,fits k.2.1.2.2.1⟩
  intro z k
  exact away_bound (X:=X) (x:=x) (r:=r) (y:=(child P Y y z.2 z.1).1) P ha k.1 pp dp du rn
    (fun v hv => (e (f (z,v)) hv).1) (fun v hv => b (f (z,v)) hv)

def sumCost (P : Density T) (C D R p r δ : ℝ) :=
  (density P D R * p / r^2) * (C*(2*δ)*size R) +
    (price (remainder P) R * p^3 / δ^6) * (T*(T*size R))

lemma sum_bound (g : BadLength P C) (cn : 0 ≤ C) (h : Parent T D Y) (ha : a ∈ Icc 0 T)
    (pp : 0 < p) (rp : 0 < r) (ru : r ≤ 1) (rn : 0 ≤ R) (dp : 0 < δ) (du : δ ≤ 1)
    (m : MeasurableSet S) (e : ∀ z ∈ S, aims P X Y x y R p r a z) :
    volume S ≤ ENNReal.ofReal (sumCost P C D R p r δ) := by
  let B : Set Timed := Prod.fst ⁻¹' critical (cut P X x ha) (2*δ)
  have k : MeasurableSet B := measurable_fst (critical_meas _ _)
  have o := critical_bound g h ha pp rp ru rn dp.le (m.inter k) (fun z u => e z u.1) (fun _ u => u.2)
  have f := regular_bound ha pp rn dp du (m.diff k) (fun z u => e z u.1) (fun _ u => u.2)
  have tn := ha.1.trans ha.2
  have a₁ := density_nn P h.nn rn tn
  have a₂ := price_nn (remainder_nn P tn) rn
  have a₃ := size_nn rn
  unfold sumCost
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (p:=C*(2*δ)) (by positivity),
    ENNReal.ofReal_mul (p:=price _ _ * _ / _) (by positivity)]
  exact (measure_mono (show S ⊆ S ∩ B ∪ S \ B from fun l z => by
    by_cases t : l ∈ B
    · exact Or.inl ⟨z,t⟩
    exact Or.inr ⟨z,t⟩)).trans ((measure_union_le ..).trans (add_le_add o f))

end
end CoulombR12.Fork
