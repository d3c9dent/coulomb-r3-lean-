import CoulombR12.CycleDrift.Travel

/-! Propagate discrepancies from a displaced root, with arbitrary prescribed forces. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleDrift
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Sync PinMoment Repeat TreeVolume
open Restoration (castPin)
open CycleVisit (gain gp)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Returns.Force.go Density.move
variable {n : ℕ} {P : GroupSystem n} {a T s t W C x r : ℝ}
    {F : FlowData a T} {i : Fin n} {Z : PhasePoint}
open CycleLocal Returns
open CycleShift (amp amp_ge)
variable {U : Force T}

open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {o u v y z : V}
  {tree : G.IsTree} {f : V → Fin n} {X : V → PhasePoint} {l : ℕ} {Φ : V → Force T}

def Tame (F : FlowData a T) (P : GroupSystem n) (f : V → Fin n) (Φ : V → Force T) (X : V → PhasePoint) (W : ℝ) :=
  ∀ y, ∀ t ∈ Icc (-a) P.t₁, ‖sep F P (f y) (Φ y) (X y) t‖ ≤ W

structure Aligned (F : FlowData a T) (P : GroupSystem n) (f : V → Fin n) (Φ : V → Force T) (X : V → PhasePoint)
    (tree : G.IsTree) (o : V) (x : ℝ) : Prop where
  root : ∃ s ∈ Icc (-a) P.t₁, ‖sep F P (f o) (Φ o) (X o) s‖ ≤ x
  pin : ∀ y (h : 0 < G.dist o y), ∃ s ∈ Icc (-a) P.t₁,
    let z := treeParent G tree o y h
    ‖sep F P (f y) (Φ y) (X y) s - sep F P (f z) (Φ z) (X z) s‖ ≤ x

theorem tame (ht₁ : P.t₁ ≤ T) (b : ∀ y, Follows F P (f y) (Φ y) W)
    (r : Aligned F P f Φ X tree o x) (w : 0 ≤ x) (p : 0 ≤ W)
    (ct : Fintype.card V ≤ l) : Tame F P f Φ X (amp F ^ l * (x+W)) := by
  have pw (k : ℕ) : x + W ≤ amp F ^ k * (x + W) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (amp_ge _))
  have g (y : V) (t : ℝ) (ht : t ∈ Icc (-a) P.t₁) :
      ‖sep F P (f y) (Φ y) (X y) t‖ ≤ amp F ^ (G.dist o y+1) * (x+W) := by
    rw [pow_succ,mul_right_comm]
    induction y using WellFounded.induction (measure (G.dist o)).wf generalizing t with
    | h y ih =>
      by_cases k : y = o
      · subst y
        obtain ⟨s,hs,e⟩ := r.root
        refine step ht₁ (b _) hs ht ?_ (pw _) w p
        exact e.trans (le_add_of_nonneg_left ((add_nonneg w p).trans (pw _)))
      have d : 0 < G.dist o y := Nat.pos_of_ne_zero fun v =>
        k (tree.connected.dist_eq_zero_iff.mp v).symm
      let z := treeParent G tree o y d
      have j : G.dist o z + 1 = G.dist o y := (treeParent_spec _ tree o y d).2
      obtain ⟨s,hs,e⟩ := r.pin y d
      have q := ih z (show G.dist o z < G.dist o y by omega) s hs
      rw [mul_right_comm,← pow_succ,j] at q
      refine step ht₁ (b _) hs ht ?_ (pw _) w p
      exact (norm_le_norm_sub_add _ (sep F P (f z) (Φ z) (X z) s)).trans
        ((add_le_add e q).trans_eq (add_comm ..))
  intro y t ht
  exact (g y t ht).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (amp_ge _) (Nat.le_trans (VelocityTest.path_short tree o y) ct)) (by positivity))


end
end CoulombR12.CycleDrift
