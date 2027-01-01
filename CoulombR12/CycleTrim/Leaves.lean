import CoulombR12.CycleTrim.Weight

/-! Integrate the off-circuit phase variables in the forest of attached trees. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrim
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion
open Spread (Loop atom atom_m skim skim_m trim roundTrip Layout liftOut)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T C Q : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {K : Set PhasePoint} {c : Loop V}

def leaves (c : Loop V) (F : FlowData a T) (H : V → Force T)
    (K : Set PhasePoint) (p q τ : V → ℝ) (P : V → PhasePoint) :=
  rim c F H K p q (skim c.rim τ) (skim c.rim P) *
    ∏ i : {i // i ∉ c.rim}, atom 1 (p i.val) (q i.val) (P i.val)

lemma rim_fixed (m : MeasurableSet K) :
    Measurable (rim c F H K p q (skim c.rim τ)) :=
  (rim_m m).comp (measurable_const.prodMk measurable_id)

lemma leaves_m (m : MeasurableSet K) : Measurable (leaves c F H K p q τ) :=
  ((rim_fixed m).comp (skim_m _)).mul
    (Finset.measurable_prod _ fun i _ => (atom_m ..).comp (measurable_pi_apply i.val))

/-- Only the vertices of the fundamental circuit need a localization constraint. -/
def localized (s : Finset V) (K : Set PhasePoint) := skim s ⁻¹' within s K

lemma localized_m (s : Finset V) (m : MeasurableSet K) :
    MeasurableSet (localized s K) := (within_m m).preimage (skim_m _)

lemma all_local (s : Finset V) (l : P ∈ within V K) : P ∈ localized s K :=
  fun i _ => l i.val (mem_univ _)

def restricted (F : FlowData a T) (H : V → Force T) (r : V → V) (s : Finset V)
    (K : Set PhasePoint) (p q τ : V → ℝ) (P : V → PhasePoint) :=
  (localized s K).indicator (fun Y => ∏ i, atom 1 (p i) (q i) (diff F H r τ Y i)) P

lemma phase_le :
    restricted F H c.pred c.rim K p q τ P ≤
      leaves c F H K p q τ (patch (diff F H c.pred τ) c.rimᶜ P) := by
  by_cases g : P ∈ localized c.rim K
  · have b : skim c.rim (patch (diff F H c.pred τ) c.rimᶜ P) ∈ within c.rim K := by
      intro i _
      simpa [skim,patch] using (show P i.val ∈ K from g i (mem_univ _))
    rw [restricted,indicator_of_mem g,c.product_split,leaves,rim,phase,indicator_of_mem b]
    apply le_of_eq
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      simp [skim,CycleMotion.diff,patch,c.step]
    apply Finset.prod_congr rfl
    intro i _
    simp [patch,i.2]
  rw [restricted,indicator_of_notMem g]
  exact bot_le

lemma fixed (c : Loop V) (F : FlowData a T) (H : V → Force T)
    (m : MeasurableSet K) (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i) (cap : ∀ i, q i ≤ Q) (τ : V → ℝ) :
    (∫⁻ P, restricted F H c.pred c.rim K p q τ P) ≤
      (∫⁻ Y, rim c F H K p q (skim c.rim τ) Y) *
        ENNReal.ofReal (Q^2 * unitBallVolumeR3^2)^c.rem := by
  refine (lintegral_mono fun P => phase_le (c:=c) (P:=P)).trans ?_
  refine ((forest_mp F H c.rest τ).1.lintegral_comp
    (leaves_m (F:=F) (H:=H) (c:=c) (p:=p) (q:=q) (τ:=τ) m)).le.trans ?_
  unfold leaves
  rw [trim c.rim _ (fun i => atom 1 (p i) (q i)) (rim_fixed m) (fun _ => atom_m ..)]
  apply mul_le_mul_right
  simpa [Spread.Loop.rem] using Finset.prod_le_prod (s:=Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset {j // j ∉ c.rim})) =>
      atom_mass (pp i.val) (qp i.val) (cap i.val))

end
end CoulombR12.CycleTrim
