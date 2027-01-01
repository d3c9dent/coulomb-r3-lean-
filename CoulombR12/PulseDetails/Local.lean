import CoulombR12.Passages.Bulk
import CoulombR12.Passages.Individual
import CoulombR12.Angles.Peaks

/-! Any nonempty compact part of a short cell has its own earliest minimum, with the same constants and initial speed as the full prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PulseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages
variable {N k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {B : VlasovBackground} {T Tbar A₀ L Θ R ℓ H M A β W γ ε s t : ℝ} {I : Set ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

theorem earliest (F : Profile P i j) (sub : I ⊆ Icc 0 P.t₁)
    (ci : IsCompact I) (ne : I.Nonempty) :
    ∃ u ∈ I, (∀ t ∈ I, P.r i j u ≤ P.r i j t) ∧
      (∀ t ∈ I, P.r i j t ≤ P.r i j u → u ≤ t) := by
  have cont := F.law.cont.mono sub
  obtain ⟨a,y,h⟩ := ci.exists_isMinOn ne cont
  let U := I ∩ P.r i j ⁻¹' {P.r i j a}
  have comp : IsCompact U := ci.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed ci.isClosed isClosed_singleton) inter_subset_left
  have m : sInf U ∈ U := comp.sInf_mem ⟨a,y,rfl⟩
  have val : P.r i j (sInf U) = P.r i j a := m.2
  refine ⟨_,m.1,fun t ht => val.trans_le (h ht),fun t ht le => csInf_le comp.bddBelow ?_⟩
  exact ⟨ht,((le.trans_eq val).antisymm (h ht))⟩

theorem local_profile (F : Profile P i j) (q : pulseTheta P.N F.p F.Q ≤ Θ)
    (sub : I ⊆ Icc 0 P.t₁) (ci : IsCompact I) (ne : I.Nonempty)
    (short : ∀ u ∈ I, ∀ t ∈ I, |t-u| ≤ 4*F.lag) :
    ∃ u ∈ I, (∀ t ∈ I, P.r i j u ≤ P.r i j t) ∧
      (∀ t ∈ I, P.r i j t ≤ P.r i j u → u ≤ t) ∧
      (P.N * P.r i j u * F.Q^2)⁻¹ ≤ Θ ∧
      ∀ t ∈ I, F.c*(P.r i j u + F.Q*|t-u|) ≤ P.r i j t ∧
        P.r i j t ≤ F.C*(P.r i j u + F.Q*|t-u|) := by
  obtain ⟨u,hu,h,z⟩ := earliest F sub ci ne
  refine ⟨u,hu,h,z,?_,fun t ht =>
    ⟨F.wide _ (sub hu) _ (sub ht) (short u hu t ht) (h t ht),F.spread _ (sub hu) _ (sub ht)⟩⟩
  refine le_trans ?_ q
  rw [pulseTheta,one_div]
  have := P.hN
  have := F.p_pos
  have := F.hQ
  apply inv_anti₀ (by positivity)
  gcongr
  exact F.minimum u (sub hu)

end
end CoulombR12.PulseDetails
