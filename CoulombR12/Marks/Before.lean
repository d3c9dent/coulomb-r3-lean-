import CoulombR12.Marks.Jump
import CoulombR12.Marks.Tests

/-! Passage to the first occurrence. The marked mass bound is established
without any bulk or tree hypotheses, so it may be used to recover them. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {Λ : Finset ℝ} {ν ε x : ℝ}

structure Before (B : VlasovBackground) (P : GroupSystem n)
    (Tbar A ψ ε : ℝ) (Λ : Finset ℝ) : Prop where
  h0 : P.t₀ = 0
  pos : 0 < P.t₁
  three : 3 ≤ P.N
  bp : 0 < Tbar
  ap : 0 < A
  no : prior B P Tbar A ψ ε Λ

namespace Before
variable (h : Before B P Tbar A ψ ε Λ)
include h

theorem before : ∀ᶠ v in 𝓝[<] P.t₁, v ∈ Ico 0 P.t₁ := by
  filter_upwards [Ioo_mem_nhdsLT h.pos] with v hv
  exact ⟨hv.1.le,hv.2⟩

theorem mass (e : LocalEdge P) :
    Tendsto (wt e B.T Tbar A) (𝓝[<] P.t₁) (𝓝 (weight e B.T Tbar A)) := by
  have a := wt_cont h.h0 B.hT h.bp h.ap h.three e
  rw [← a.2]
  exact (a.1.tendsto P.t₁).mono_left nhdsWithin_le_nhds

theorem adjacent (bad : ¬ low e B.T Tbar A d) :
    ∀ᶠ v in 𝓝[<] P.t₁, neighbor e B.T Tbar A (P.N^d) v := by
  unfold low at bad
  push Not at bad
  obtain ⟨f,a,b⟩ := bad
  filter_upwards [(h.mass f).eventually_const_lt b] with v hv
  exact ⟨f,a,hv.le⟩

theorem crossing (bad : P.N^d < e.initialScale * weight e B.T Tbar A ∨
    ¬ low e B.T Tbar A d) :
    ∀ᶠ v in 𝓝[<] P.t₁, large e B.T Tbar A (P.N^d) v := by
  rcases bad with b|b
  · filter_upwards [((h.mass e).const_mul e.initialScale).eventually_const_lt b] with v hv
    exact Or.inl hv.le
  · exact (h.adjacent b).mono fun _ hv => Or.inr hv

theorem marked_bound (tag : marked B ψ e) :
    e.initialScale * weight e B.T Tbar A ≤ P.N^(100*ψ) ∧ low e B.T Tbar A (100*ψ) := by
  by_contra bad
  have o : P.N^(100*ψ) < e.initialScale * weight e B.T Tbar A ∨ ¬low e B.T Tbar A (100*ψ) :=
    or_iff_not_imp_left.mpr fun z i => bad ⟨le_of_not_gt z,i⟩
  obtain ⟨v,m,u⟩ := (h.before.and (h.crossing o)).exists
  exact h.no v m e (Or.inl ⟨tag,Or.inl u⟩)

theorem peak_left (e : LocalEdge P) : Tendsto (top e) (𝓝[<] P.t₁) (𝓝 (primary e)) :=
  (trace h.h0 e).primary_left h.pos

theorem second_left (e : LocalEdge P) (l : cell B.T B.L0 < P.t₁) :
    Tendsto (again e (cell B.T B.L0)) (𝓝[<] P.t₁) (𝓝 (secondary e (cell B.T B.L0))) :=
  (trace h.h0 e).secondary_left (cell_spec B.hT B.hL0).1 l

theorem marked_cap (tag : marked B ψ e) (ap : cal.Applies e)
    (m : Jump cal Λ ψ P.N) (hv : ν ∈ Λ) :
    Angles.cap e (cell B.T B.L0) ν := by
  rcases le_or_gt P.t₁ (cell B.T B.L0) with l|l
  · exact m.cap ap hv l
  intro a
  by_contra! b
  obtain ⟨v,g,x,y⟩ := (h.before.and (((h.peak_left e).eventually_const_lt a).and
    ((h.second_left e l).eventually_const_lt b))).exists
  exact h.no v g e (Or.inl ⟨tag,Or.inr ⟨ν,hv,x.le,y.le⟩⟩)

end Before
end Passages.Marks
end
end CoulombR12
