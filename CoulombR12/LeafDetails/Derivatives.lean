import CoulombR12.LeafDetails.Bounds
import CoulombR3.Section1.Probe

/-! Ordinary derivatives on the interior of every leaf, from the integral formulation and continuity of the prescribed field. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.LeafDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}

variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}

theorem differentiate {x y : ℝ → R3} (h : ContinuousOn y (Icc c d))
    (int : ∀ u ∈ Icc c d, x u - x t = ∫ v in t..u, y v)
    (ht : t ∈ Ioo c d) : HasDerivAt x (y t) t := by
  have a := Icc_mem_nhds ht.1 ht.2
  have m := Ioo_subset_Icc_self ht
  have u := h.integrableOn_Icc (μ:=volume)
  have g := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem u.aestronglyMeasurable a
  have z := intervalIntegral.integral_hasDerivAt_right
    (u.mono_set (uIcc_subset_Icc m m)).intervalIntegrable g (h.continuousAt a)
  refine (z.add_const (x t)).congr_of_eventuallyEq ?_
  filter_upwards [a] with v hv
  exact sub_eq_iff_eq_add.mp (int v hv)

theorem derivatives (h : IsNetGroup B.E B.L0 B.C0 B.Emax b N s f X)
    (bs : s ≤ B.T) (sub : Icc c d ⊆ X.J) (ht : t ∈ Ioo c d) (i : Fin k) :
    HasDerivAt (X.x i) (X.v i t) t ∧ HasDerivAt (X.u i) (X.uDeriv i t) t := by
  have x := (X.hx_cont i).mono sub
  have m := sub (Ioo_subset_Icc_self ht)
  have img : MapsTo (fun t => (t,X.x i t)) (Icc c d) (Icc 0 B.T ×ˢ (univ : Set R3)) := by
    intro v hv
    have e : v ∈ Icc X.t₀ X.t₁ := sub hv
    rw [X.ht₀,h.2.1] at e
    exact ⟨⟨e.1,e.2.trans bs⟩,mem_univ _⟩
  have g : ContinuousOn (X.F i) (Icc c d) :=
    (B.hE_cont.comp (continuousOn_id.prodMk x) img).congr fun v _ => h.2.2.2.2.2.2.2.1 i v
  have z : ContinuousOn (X.uDeriv i) (Icc c d) := by
    have a := ((X.coulombSum_continuousOn i).mono sub).add g
    unfold GroupSystem.uDeriv
    simp only [X.hB_zero,add_zero]
    exact a
  exact ⟨differentiate ((X.hv_cont i).mono sub)
    (fun v hv => X.hx_int i _ m _ (sub hv)) ht,
    differentiate z (fun v hv => X.hu_int i _ m _ (sub hv)) ht⟩

end
end CoulombR12.LeafDetails
