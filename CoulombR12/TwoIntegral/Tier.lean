import CoulombR12.TwoIntegral.Frozen

/-! The dyadic range of the heavy edge determines the sole direct loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open TreeVolume
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords hiding Model Scene
open TwoChords.CoreGraph SimpleGraph Section2.Sync
open TwoChords.Residence (base thin thick Moves)
open CoulombR3.Section4.Marginal (Free)
open VelocityTest Reduction
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open CoulombR12.ShortRank (Model Scene)
open CoulombR12.PairKernel (Admit Conclusion Regime Dyadic Speed Tight)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E C K H D Z M μ Q R d t W N : ℝ}
    {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {X Y : ℝ → PhasePoint} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {V : Type} [Fintype V] [DecidableEq V] {G B : SimpleGraph V}
    {S : Finset V} {i j x y z : V} {u : V → Fin n}
    {L : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ} {e f : Sym2 V}
    {J : V → PhasePoint} {gain : Bool}

def tier (M : ℝ) := decide (M ≤ 1/2 - ι₀)

def DM (n : ℕ) (M : ℝ) : ℝ :=
  if M ≤ 1/2-ι₀ then 1 else (n:ℝ)^(1/3:ℝ)

lemma expansion_eq (n : ℕ) (M : ℝ) : expansion n (tier M) = DM n M := by
  simp [expansion,tier,DM]

structure Heavy (h : History F w A n μ₁) (u : V → Fin n) (i j : V) (M Q : ℝ) : Prop where
  apex : ∃ g : LocalEdge h.P, h.o = some g ∧ name g = s(u i,u j) ∧
    PairKernel.mass F.base A g ≤ 2*(n:ℝ)^M ∧ g.initialScale ≤ Q ∧ Q ≤ 2*g.initialScale

namespace Heavy
variable {h : History F w A n μ₁} (s : Heavy h u i j M Q)
include s

lemma first (p : 1 ≤ (n:ℝ)) : First h (tier M) := by
  intro e g o
  obtain ⟨g',o',_,b,_⟩ := s.apex
  have t := Option.some.inj (o'.symm.trans o)
  subst g'
  unfold PairKernel.FirstRange
  rw [h.count]
  exact b.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    p (of_decide_eq_true e)) (by norm_num))

lemma avoid (inj : Injective u) : Avoid h u (rest i j) := by
  intro x m g o
  obtain ⟨g',o',a,_⟩ := s.apex
  have t := Option.some.inj (o'.symm.trans o)
  subst g'
  have d := inj.ne (mem_rest.mp m).1
  have f := inj.ne (mem_rest.mp m).2
  rcases Residence.same_at a with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> exact ⟨by assumption,by assumption⟩

lemma priced (le : C/Q ≤ W) : Priced h u (rest i j) C W := by
  intro x m y p d
  obtain ⟨g,o,a,_,v,z⟩ := s.apex
  refine ⟨g,Q,o,?_,v,z,le⟩
  simp only [rest,Finset.mem_compl,not_not,Finset.mem_insert,Finset.mem_singleton] at m p
  rw [a,Sym2.eq_iff]
  rcases m with rfl|rfl <;> rcases p with rfl|rfl <;>
    first | exact (d rfl).elim | tauto
end Heavy

end
end CoulombR12.TwoIntegral
