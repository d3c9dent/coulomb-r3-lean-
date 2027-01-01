import CoulombR12.RecordCover.Count

/-! Keep only realized records. A single chosen group serves all trajectories with that record, with simultaneous control at every time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RecordCover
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
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}
open TreeRecords
variable {M : TestGroup k → Prop} {T T' : DyadicTree}
open TraversalDetails
variable {J : ℕ}

def Tracks (B : VlasovBackground) (k n : ℕ) (s b δ A R : ℝ) :=
  ∃ (m : ℕ) (labels : Fin m → Fin k → Fin n) (reps : Fin m → TestGroup k),
    (m:ℝ) ≤ R ∧ (∀ r, IsNetGroup B.E B.L0 B.C0 B.Emax b n s (reps r).cls (reps r)) ∧
    ∀ (u : Fin k → Fin n) (f : Fin k → ℕ) (X : TestGroup k),
      IsNetGroup B.E B.L0 B.C0 B.Emax b n s f X →
      ∃ r, labels r = u ∧
        (∀ i j, (reps r).cls i = (reps r).cls j ↔ X.cls i = X.cls j) ∧
        (∀ i, ∀ t ∈ Icc 0 s, ‖X.x i t - (reps r).x i t‖ ≤ A*δ*b) ∧
        (∀ i, ∀ t ∈ Icc 0 s, ‖X.v i t - (reps r).v i t‖ ≤ A*b)

theorem realized (B : VlasovBackground) (hk : 0 < k) (np : 1 ≤ (n:ℝ)) (nb : (n:ℝ)⁻¹ ≤ b)
    (sn : 0 ≤ s) (cp : 0 ≤ C) (du : δ ≤ 1) (J : ℕ)
    (each : ∀ (f : Fin k → ℕ) (X : TestGroup k), IsNetGroup B.E B.L0 B.C0 B.Emax b n s f X →
      ∃ T : DyadicTree, legal s n δ C X T 0 0 ∧ T.leaves ≤ J) :
    Tracks B k n s b δ (stability k C B.L0) (budget k n J B.C0 C B.L0) := by
  have pn := zero_lt_one.trans_le np
  obtain ⟨W,w,h⟩ := all_books B hk np nb sn cp du J
  let U := W.filter fun e => ∃ X, admissible B s b δ C e X
  let eqv := (Finset.equivFin U).symm
  have get (r : Fin U.card) : ∃ X, admissible B s b δ C (eqv r).val X :=
    (Finset.mem_filter.mp (eqv r).property).2
  choose reps g using get
  refine ⟨U.card,(fun r => (eqv r).val.1.1),reps,
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans w,fun r => ?_,?_⟩
  · rw [IsNetGroup.cls_eq (g r).1]
    exact (g r).1
  intro u f X x
  let a : Fin k → Fin k := canonicalClsFun X.cls
  have can : IsNetGroup B.E B.L0 B.C0 B.Emax b n s (fun i => (a i : ℕ)) X.canonicalize := by
    have c := IsNetGroup.relabel (cls' := fun i => (a i : ℕ))
      (hcls := fun i j => canonicalClsFun_coe_eq_iff X.cls i j) x
    simpa [TestGroup.canonicalize,a] using c
  obtain ⟨T,y,p⟩ := each _ _ can
  let e : Book n k J := ((u,a,⟨T,p⟩),logbook s n b X.canonicalize T 0 0)
  have z : admissible B s b δ C e X.canonicalize := ⟨can,y,rfl⟩
  have mem : e ∈ U := Finset.mem_filter.mpr ⟨h e _ z,_,z⟩
  let r := eqv.symm ⟨e,mem⟩
  have er : (eqv r).val = e := by simp [r]
  have ok := g r
  rw [er] at ok
  have same (t : ℝ) (ht : t ∈ Icc 0 s) :=
    matching hk pn ((inv_pos.mpr pn).trans_le nb) sn cp du can ok.1 y ok.2.1 ok.2.2.symm
      (t := t) (by simpa [dyadInterval] using ht)
  refine ⟨r,congrArg (fun a : Book n k J => a.1.1) er,?_,?_,?_⟩
  · intro i j
    rw [IsNetGroup.cls_eq ok.1]
    exact canonicalClsFun_coe_eq_iff X.cls i j
  · exact fun i t ht => (same t ht i).1
  · exact fun i t ht => (same t ht i).2

end
end CoulombR12.RecordCover
