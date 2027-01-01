import CoulombR12.TwoObserved.Low

/-! The fixed heavy edge supplies the discount and cannot occur among the tested edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoObserved
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Route w U} {c : Pick r} {g : Mount r}
    {I : Type} [Fintype I] {B : SimpleGraph r.J.verts}
    {b : Deck B I (TwoFee.gate F w H)}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {z : TwoWeights.omitted r → ℝ}
    {L : r.J.verts → ℝ → PhasePoint} {v : TreeVolume.Times r.q}
    {Z : r.J.verts → PhasePoint} {τ : Sym2 r.J.verts → ℝ}

variable {h₁ : History F w A n μ₁}
    {b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
      (Others g.slot) (TwoFee.gate F w H)}
    {j : RoughPin} {p₁ : Others g.slot → RoughPin} {x₀ x₁ : PhasePoint} {m₀ : ℝ}
    {clock : (Core r.q r.J → RoughPin) → ℝ} {y₁ : Config (Core r.q r.J)}

/-- The retained heavy slot in the dyadic weight and initial speed bands. -/
structure Peak (h₁ : History F w A n μ₁) (g : Mount r) (M Q : ℝ) : Prop where
  picked : ∃ e : LocalEdge h₁.P, h₁.o = some e ∧ g.Attached e ∧
    (n:ℝ)^M ≤ PairKernel.mass F.base A e ∧ PairKernel.mass F.base A e ≤ 2*(n:ℝ)^M ∧
    e.initialScale ≤ Q ∧ Q ≤ 2*e.initialScale

namespace Peak
variable (u : Peak h₁ g M Q)
include u

lemma heavy : TwoIntegral.Heavy h₁ (code r) g.left g.right M Q := by
  obtain ⟨e,a,l,_,t,b⟩ := u.picked
  exact ⟨e,a,by rw [l.1,l.2];rfl,t,b⟩

lemma retained : TwoWeights.claims h₁ r M := by
  obtain ⟨e,a,l,t,_⟩ := u.picked
  have m : label r.q g.slot.val ∈ TwoWeights.tree r :=
    Finset.mem_inter.mpr ⟨(FirstEquality.mem_retained _).mpr ⟨_,rfl⟩,
      (Set.Finite.mem_toFinset _).mpr ((Finset.mem_filter.mp
        ((Chords.inside_mem (J₁:=r.J) g.slot.val).mpr g.slot.property)).2)⟩
  refine .inr ⟨_,m,?_⟩
  rw [g.label_at l,name,Reduction.labels_inverse]
  exact t

lemma off (i : Others g.slot ⊕ Fin 2) :
    some (actual h₁ r (aside g c) i) ≠ h₁.o := by
  obtain ⟨e,a,l,_⟩ := u.picked
  intro eq
  have t := Option.some.inj (eq.trans a)
  have n : (aside g c).edge i ≠ s(g.left,g.right) := by
    have w₀ := (aside g c).mem i
    rw [TwoLayout.erase (TwoLayout.adj g c)] at w₀
    exact (Finset.mem_erase.mp w₀).1
  have m := SimpleGraph.mem_edgeFinset.mp ((aside g c).mem i)
  have f := identify (h:=h₁) (r:=r)
    (SimpleGraph.edgeSet_mono (CoreGraph.outside_le.trans
      (TwoLayout.original (Seat.zero r) c)) m)
  apply n
  apply Spread.injectE r.J
  refine f.symm.trans ((congrArg name t).trans ?_)
  change name e = s(code r g.left,code r g.right)
  rw [l.1,l.2];rfl

end Peak

end
end CoulombR12.TwoObserved
