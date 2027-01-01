import CoulombR12.Marks.Closed

/-! Existence of a first hit among all pair tests. These lemmas
also admit extra closed tests on the same history. -/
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

variable (hP : IsPhysicalSystem B S w s P)
    (bt : 0 < Tbar) (ap : 0 < A) (n₃ : 3 ≤ P.N)
include hP bt ap n₃

theorem neighbor_closed (x : ℝ) (e : LocalEdge P) :
    ClosedOn (Icc 0 P.t₁) (neighbor e B.T Tbar A x) := by
  exact ClosedOn.some (K := {f | e.Adj f}) (D := fun f t => x ≤ wt f B.T Tbar A t)
    (finite_univ.subset (subset_univ _))
    (fun f _ => isClosed_Icc.isClosed_le continuousOn_const
      (wt_cont hP.2.2.1 B.hT bt ap n₃ f).1.continuousOn)

theorem large_closed (x : ℝ) (e : LocalEdge P) :
    ClosedOn (Icc 0 P.t₁) (large e B.T Tbar A x) :=
  ClosedOn.either (isClosed_Icc.isClosed_le continuousOn_const
    (continuousOn_const.mul (wt_cont hP.2.2.1 B.hT bt ap n₃ e).1.continuousOn))
    (neighbor_closed hP bt ap n₃ x e)

theorem occurs_closed (ψ ε : ℝ) (Λ : Finset ℝ) (e : LocalEdge P) :
    ClosedOn (Icc 0 P.t₁) (occurs B Tbar A ψ ε Λ e) := by
  have z := cell_spec B.hT B.hL0
  have h := hP.2.2.1
  have x := P.hN
  by_cases tag : marked B ψ e
  · unfold occurs
    simp only [tag,true_and,not_true,false_and,or_false]
    refine ClosedOn.either (large_closed hP bt ap n₃ _ e) ?_
    exact ClosedOn.some (K:=(↑Λ : Set ℝ)) (D:=fun (ν : ℝ) t => P.N^(2*ν) ≤ top e t ∧
      P.N^(-3*ν/2) ≤ again e (cell B.T B.L0) t) Λ.finite_toSet (fun _ _ =>
        ClosedOn.both (isClosed_Icc.isClosed_le continuousOn_const (top_cont h e))
          (again_closed h e z.1 (Real.rpow_pos_of_pos x _)))
  · unfold occurs
    simp only [tag,false_and,not_false_eq_true,true_and,false_or]
    refine ClosedOn.both (isClosed_Icc.isClosed_le (signal_cont hP e) continuousOn_const) ?_
    exact ClosedOn.either
      (ClosedOn.both (large_closed hP bt ap n₃ _ e) (again_closed h e z.1 (Real.rpow_pos_of_pos x _)))
      (ClosedOn.either (product_closed h e z.1 (Real.rpow_pos_of_pos x _))
        (ClosedOn.both (neighbor_closed hP bt ap n₃ _ e)
          (product_closed h e z.1 (Real.rpow_pos_of_pos x _))))

theorem find_first {U : Set ℝ} (u : IsClosed U)
    (zero : 0 ∉ U ∧ ∀ e : LocalEdge P, ¬ occurs B Tbar A ψ ε Λ e 0)
    (exists_hit : ∃ t ∈ Icc 0 P.t₁, t ∈ U ∨ ∃ e : LocalEdge P, occurs B Tbar A ψ ε Λ e t) :
    ∃ t ∈ Ioc 0 P.t₁, (t ∈ U ∨ ∃ e : LocalEdge P, occurs B Tbar A ψ ε Λ e t) ∧
      ∀ v ∈ Ico 0 t, v ∉ U ∧ ∀ e : LocalEdge P, ¬occurs B Tbar A ψ ε Λ e v := by
  have h : ClosedOn (Icc 0 P.t₁) (fun t => ∃ e : LocalEdge P, occurs B Tbar A ψ ε Λ e t) := by
    simpa only [mem_univ,true_and] using ClosedOn.some (K:=univ) (D:=occurs B Tbar A ψ ε Λ)
      finite_univ (fun e _ => occurs_closed hP bt ap n₃ ψ ε Λ e)
  let E := {t ∈ Icc 0 P.t₁ | t ∈ U ∨ ∃ e : LocalEdge P, occurs B Tbar A ψ ε Λ e t}
  have k : IsCompact E := isCompact_Icc.of_isClosed_subset
    (ClosedOn.either (ClosedOn.of_closed isClosed_Icc u) h) (fun _ i => i.1)
  obtain ⟨t,u,v⟩ := exists_hit
  have l := k.isLeast_sInf (show E.Nonempty from ⟨t,u,v⟩)
  obtain ⟨⟨p,q⟩,r⟩ := l.1
  refine ⟨_,⟨p.lt_of_ne (fun eq => ?_),q⟩,r,?_⟩
  · rw [← eq] at r
    exact r.elim zero.1 (fun ⟨e,g⟩ => zero.2 e g)
  · intro y h
    have a : y ∉ E := fun g => h.2.not_ge (l.2 g)
    have b := (show y ∈ Icc 0 P.t₁ from ⟨h.1,h.2.le.trans q⟩)
    exact ⟨fun i => a ⟨b,Or.inl i⟩,fun e g => a ⟨b,Or.inr ⟨e,g⟩⟩⟩
end Passages.Marks
end
end CoulombR12
