import CoulombR12.ShortRank.Charge

/-! R12 short-cover version of ATG LedgerReduce. All edge integration domains retain their chosen cover interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortRank
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles SimpleGraph Section2.Sync
open TreeVolume hiding scale
open scoped Interval ContDiff
open TwoChords TwoChords.CoreGraph Lag FirstEquality
open CoulombR12.CoverCuts (Splits Along)
set_option linter.unusedSectionVars false
variable {B : ExtendedBackground} {L : RoughSpatialField}
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

variable {M : Model V} {L₁ : Scene B V}

namespace Model

variable {φ χ ψ : (V → PhasePoint) → ℝ≥0∞}

variable (r₀ : M.ready L₁ G S) (hx : x ∈ S)
    (a₀ : G.Adj x u) (c₀ : G.Adj x v) (ne : u ≠ v)

include r₀ hx a₀ c₀ ne

lemma joint_residual (q : Ground (G.deleteIncidenceSet x) (S.erase x)) (P : V → PhasePoint) :
    M.joint L₁ G S P x u v ≤
      M.bill B * ENNReal.ofReal (M.rate s(x,u)) * M.fee *
      M.residual L₁ (S.erase x) x u v P := by
  by_cases h : u ∈ S.erase x ∨ v ∈ S.erase x
  · rw [residual, ite_eq_left h, sugar, ← mul_assoc, mul_assoc _ M.fee]
    have w := joint_le r₀ hx a₀ c₀ ne (r₀.2.2.2.1.same q a₀ c₀ hx) measurableSet_Icc
      (Subset.rfl : Kick.span B ⊆ Kick.span B) (P:=P) (fun _ _ ht => ht.1)
    exact w.trans (mul_le_mul' (le_trans (mul_le_mul' (M.two_le B) le_rfl)
      (le_mul_of_one_le_right' M.fee_covers)) le_rfl)
  obtain ⟨hu,hv⟩ := not_or.mp h
  have lu := live_of_adj (S:=S) (x:=u) (fun m =>
    hu (Finset.mem_erase.mpr ⟨a₀.ne.symm,m⟩)) a₀.symm
  have lv := live_of_adj (S:=S) (x:=v) (fun m =>
    hv (Finset.mem_erase.mpr ⟨c₀.ne.symm,m⟩)) c₀.symm
  simp only [residual, ite_eq_right h, Pi.one_apply, mul_one]
  refine (joint_cap r₀ hx a₀ c₀ ne (r₀.2.2.2.1.same q a₀ c₀ hx) (α:=M.fee) ?_).trans
    (mul_le_mul' (mul_le_mul' (M.two_le B) le_rfl) le_rfl)
  intro z t ht
  have m := ht.2.2 _ lu _ lv ne
  rwa [lines_ne a₀.ne.symm,lines_ne c₀.ne.symm] at m

lemma joint_direct (q : Ground (G.deleteIncidenceSet x) (S.erase x)) (d : G.Adj u v) (P : V → PhasePoint) :
    M.joint L₁ G S P x u v ≤ M.bill B * M.direct s(u,v) := by
  refine (joint_cap r₀ hx a₀ c₀ ne (r₀.2.2.2.1.same q a₀ c₀ hx) (α:=M.direct s(u,v)) ?_).trans
    (mul_le_mul' (M.rate_discount ..) le_rfl)
  intro z t ht
  have m := (ht.2.1 _ _ d).2
  rwa [lines_ne a₀.ne.symm,lines_ne c₀.ne.symm] at m

omit r₀ hx in
lemma double_slice (d : G.degree x = 2) (M : Model V) (L₁ : Scene B V)
    (S : Finset V) (P : V → PhasePoint) :
    (∫⁻ z, M.cost L₁ G S (update P x z)) ≤
      M.joint L₁ G S P x u v * M.cost L₁ (G.deleteIncidenceSet x) (S.erase x) P := by
  have m (i : V) : Measurable (fun z => M.mark B G S (L₁.lines (update P x z)) s(x,i)) :=
    ((family L₁).comp (measurable_update (a:=x) P)).mark _
  unfold joint
  rw [←lintegral_mul_const _ (show Measurable (fun z => M.mark B G S (L₁.lines (update P x z)) s(x,u) *
    M.mark B G S (L₁.lines (update P x z)) s(x,v)) from (m u).mul (m v))]
  refine lintegral_mono fun z => ?_
  have l := M.split_cost L₁ G S P x z
  rwa [incidence₂ a₀ c₀ ne d,Finset.prod_insert (by simp [ne,a₀.ne.symm]),
    Finset.prod_singleton] at l

lemma reduce (d : G.degree x = 2) (q : Ground (G.deleteIncidenceSet x) (S.erase x)) (P : V → PhasePoint) :
    (∫⁻ z, M.cost L₁ G S (update P x z)) ≤
      M.bill B * ENNReal.ofReal (M.rate s(x,u)) * M.fee *
      (M.residual L₁ (S.erase x) x u v P * M.cost L₁ (G.deleteIncidenceSet x) (S.erase x) P) := by
  rw [←mul_assoc]
  exact (double_slice a₀ c₀ ne d M L₁ S P).trans
    (mul_le_mul' (joint_residual r₀ hx a₀ c₀ ne q P) le_rfl)

end Model

end
end CoulombR12.ShortRank
