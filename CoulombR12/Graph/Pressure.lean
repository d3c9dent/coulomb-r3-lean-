import CoulombR12.Graph.Terminal
import CoulombR12.Graph.Compare

/-! Converting the new rank tests to physical tree, arm, fan and
adjacent-pair bounds, prior to invoking the bulk comparison. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}
variable {r₀ : Settings} {E : Set ℝ}

open SimpleGraph CoulombR3.Section3 CoulombR3.Section3.FirstEquality Sync
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {Z D₀ : ℝ}
    {f : Sym2 (Fin n) → LocalEdge P} {r : Coordinates.Range}


structure Physical (r : Coordinates.Range) (B : VlasovBackground) (u : Settings)
    (P : GroupSystem n) : Prop where
  tree : bulkTreeCondition P B.T u.A (bulkK0 r.β)
  arms : bulkArmCondition P B.T u.A ⌊probeLog n⌋₊ r.C
  fan : FanExtendedTree (bulkWeight P B.T u.A) (bulkWeight_symm P B.T u.A) ((n:ℝ)^(2:ℝ))
  pairs : ∀ e f : LocalEdge P, e.Adj f →
    Marks.weight e B.T u.Tbar u.A * Marks.weight f B.T u.Tbar u.A ≤ P.N^(1+r.p.deltaStar)

theorem recover (eq : P.N = n) (ht : P.t₁ ≤ B.T) (u : r.δ' ≤ r.p.deltaStar)
    (b : Before B P r₀.Tbar r₀.A r₀.ψ r₀.ε Λ)
    (q : Consequences r B r₀ D Z hn (labels hn hc) P.t₁) :
    Physical r B r₀ P := by
  have H : Setup P := ⟨b.h0,b.three⟩
  let f := labels hn hc
  have a := reads H ht r₀ hn hc
  have v : ∀ i, 0 ≤ values B r₀ f i := fun _ => measureReal_nonneg
  have m : values B r₀ f ≤ sums B r₀ f P.t₁ := fun j => H.physical b (f j)
  have t := mono_tree q.tree v m
  have old : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h := Real.rpow_le_rpow_of_exponent_le old (show 1+r.δ' ≤ (2:ℝ) by linarith [r.hu])
  refine ⟨?_,?_,?_,?_⟩
  · intro D φ p w _
    rw [eq]
    exact (Stop.tree_charge t (bulkWeight_symm P B.T r₀.A) a D p
      (Nat.add_le_add_right (Stop.Tree_B r) _) w).trans h
  · intro i
    rw [eq]
    exact (Stop.arms_bill i a v _).trans ((mono_arms v m i _).trans (q.arms i))
  · intro k l D φ p w
    exact (Stop.tree_charge t (bulkWeight_symm P B.T r₀.A) a D p
      (l.trans (Nat.add_le_add_right (Stop.Tree_N r) _)) w).trans h
  · intro e g p
    rw [eq]
    exact (adjoining H ht r₀ a t (Stop.Tree_E r) e g p).trans
      (Real.rpow_le_rpow_of_exponent_le old (by linarith))

theorem at_first (hP : IsPhysicalSystem B S w s P) (u : r.δ' ≤ r.p.deltaStar)
    (cond : Terminal r D Z n) (b : Before B P r₀.Tbar r₀.A r₀.ψ r₀.ε Λ)
    (safe : ∀ v ∈ Ico 0 P.t₁, ¬cross r B r₀ D Z hn (labels hn hc) v) :
    controlled r B r₀ D Z hn (labels hn hc) P.t₁ ∧
    Consequences r B r₀ D Z hn (labels hn hc) P.t₁ ∧ Physical r B r₀ P := by
  have H : Setup P := ⟨b.h0,b.three⟩
  have c := H.endpoint hP b.pos safe
  have q := cond H (right_mem_Icc.mpr b.pos.le) c
  have t := hP.2.2.2.1.le.trans hP.2.1
  exact ⟨c,q,recover hP.2.2.2.2.1 t u b q⟩

end Passages.Graph
end
end CoulombR12
