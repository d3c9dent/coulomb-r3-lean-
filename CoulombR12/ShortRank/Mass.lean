import CoulombR12.ShortRank.Leaf

/-! R12 short-cover version of ATG LedgerMass. All edge integration domains retain their chosen cover interval. -/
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

def mass (S : Finset V) (φ : (V → PhasePoint) → ℝ≥0∞) : (V → PhasePoint) → ℝ≥0∞ :=
  lmarginal (fun _ : V => (volume : Measure PhasePoint)) S φ

lemma mass_bound (m : Measurable φ) (q : Measurable ψ) (hx : x ∈ S)
    (h : ∀ P, (∫⁻ z, φ (update P x z)) ≤ α * ψ P) (P : V → PhasePoint) :
    mass S φ P ≤ α * mass (S.erase x) ψ P := by
  unfold mass
  rw [lmarginal_erase' φ m hx]
  refine (lmarginal_mono (g:=fun y => α * ψ y) h P).trans_eq ?_
  unfold lmarginal
  exact lintegral_const_mul _ (q.comp measurable_updateFinset)

lemma mass_sum (q : Measurable ψ) (h : ∀ P, φ P ≤ ψ P + χ P) (P : V → PhasePoint) :
    mass S φ P ≤ mass S ψ P + mass S χ P := by
  unfold mass
  refine (lmarginal_mono (g:=fun y => ψ y + χ y) h P).trans_eq ?_
  unfold lmarginal
  exact lintegral_add_left (q.comp measurable_updateFinset) _

lemma mass_leaf (r : M.ready L₁ G S) (hx : x ∈ S) (d : G.degree x = 1)
    (P : V → PhasePoint) :
    mass S (M.cost L₁ G S) P ≤
      M.bill B * mass (S.erase x) (M.cost L₁ (G.deleteIncidenceSet x) (S.erase x)) P := by
  obtain ⟨u,a⟩ := (G.degree_pos_iff_exists_adj _).mp (by omega : 0 < G.degree x)
  refine mass_bound (cost_m ..) (cost_m ..) hx (fun Q => ?_) P
  refine (lintegral_mono (leaf_cost a d M L₁ S Q)).trans ?_
  rw [lintegral_mul_const _ (M.twig_m ..)]
  exact mul_le_mul' (twig_one r hx a Q) le_rfl

lemma mass_reduce (r : M.ready L₁ G S) (h : Good G S x)
    (a : G.Adj x u) (c : G.Adj x v) (ne : u ≠ v) (P : V → PhasePoint) :
    mass S (M.cost L₁ G S) P ≤
      M.bill B * ENNReal.ofReal (M.rate s(x,u)) * M.fee *
      mass (S.erase x) (fun z => M.residual L₁ (S.erase x) x u v z *
        M.cost L₁ (G.deleteIncidenceSet x) (S.erase x) z) P :=
  mass_bound (cost_m ..) ((M.residual_charge L₁ (S.erase x) x ne (r.2.2.2.1.path h.2.2 a c h.1)).meas.mul
    (cost_m ..)) h.1 (reduce r h.1 a c ne h.2.1 h.2.2) P

end Model

end
end CoulombR12.ShortRank
