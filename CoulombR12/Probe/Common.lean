import CoulombR12.Launch.Velocity

/-! One admissible observation curve for the union of all admitting prefixes. The longest prefix need not be attained. -/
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

def tracks (Z : ℝ → R3) (r s : ℝ) := {U : Curve | ∀ a ∈ Icc 0 s, dist (Z a) (U a) ≤ r}

theorem tracks_closed (Z : ℝ → R3) (r s : ℝ) : IsClosed (tracks Z r s) := by
  apply for_all
  intro a
  apply for_all
  intro _
  have t : Continuous (fun U : Curve => U a) := continuous_id.eval continuous_const
  exact isClosed_le (continuous_const.dist t) continuous_const

theorem common (Z : ℝ → R3) (r : ℝ) {M : Set Curve} (m : IsCompact M)
    [Nonempty α] (s : α → ℝ) (u : ∀ x, ∃ U ∈ M, U ∈ tracks Z r (s x)) :
    ∃ U ∈ M, ∀ x, U ∈ tracks Z r (s x) := by
  let I := fun x => M ∩ tracks Z r (s x)
  have sub {x y} (h : s x ≤ s y) : I y ⊆ I x :=
    fun _ b => ⟨b.1,fun a j => b.2 a ((Icc_subset_Icc le_rfl h) j)⟩
  have b : Directed (· ⊇ ·) I := by
    intro i j
    rcases le_total (s i) (s j) with l|l
    · exact ⟨j,sub l,subset_rfl⟩
    · exact ⟨i,subset_rfl,sub l⟩
  have c (x : α) : IsCompact (I x) := m.inter_right (tracks_closed _ _ _)
  have f (x : α) : (I x).Nonempty := by
    obtain ⟨U,g,h⟩ := u x
    exact ⟨U,g,h⟩
  obtain ⟨U,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    I b f c (fun i => (c i).isClosed)
  exact ⟨U,(mem_iInter.mp h (Classical.arbitrary α)).1,fun i => (mem_iInter.mp h i).2⟩


end
end CoulombR12.Probe
