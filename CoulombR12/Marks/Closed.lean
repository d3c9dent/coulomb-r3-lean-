import CoulombR12.Marks.RunningPair

/-! Closed-superlevel formulation of the stopping events. -/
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

def ClosedOn (s : Set ℝ) (P : ℝ → Prop) := IsClosed {x ∈ s | P x}

namespace ClosedOn
variable {I : Set ℝ} {F G : ℝ → Prop}

theorem both (a : ClosedOn I F) (b : ClosedOn I G) :
    ClosedOn I (fun t => F t ∧ G t) := by
  have h : {t ∈ I | F t ∧ G t} = {t ∈ I | F t} ∩ {t ∈ I | G t} := by ext; simp
  rw [ClosedOn,h]
  exact IsClosed.inter a b

theorem either (a : ClosedOn I F) (b : ClosedOn I G) :
    ClosedOn I (fun t => F t ∨ G t) := by
  have h : {t ∈ I | F t ∨ G t} = {t ∈ I | F t} ∪ {t ∈ I | G t} := by ext; simp
  rw [ClosedOn,h]
  exact IsClosed.union a b

theorem some {ι : Type*} {K : Set ι} {D : ι → ℝ → Prop}
    (k : K.Finite) (a : ∀ i ∈ K, ClosedOn I (D i)) :
    ClosedOn I (fun t => ∃ i ∈ K, D i t) := by
  have h : {t ∈ I | ∃ i ∈ K, D i t} = ⋃ i ∈ K, {t ∈ I | D i t} := by
    ext
    simp only [mem_ofPred_eq,mem_iUnion]
    grind
  rw [ClosedOn,h]
  exact k.isClosed_biUnion a

theorem after (p : 0 < ℓ) (a : ClosedOn (Icc ℓ s) F)
    (b : ∀ t ∈ Icc 0 s, F t → ℓ ≤ t) : ClosedOn (Icc 0 s) F := by
  have h : {t ∈ Icc 0 s | F t} = {t ∈ Icc ℓ s | F t} := by
    ext t
    exact ⟨fun x => ⟨⟨b t x.1 x.2,x.1.2⟩,x.2⟩,
      fun x => ⟨⟨p.le.trans x.1.1,x.1.2⟩,x.2⟩⟩
  rw [ClosedOn,h]
  exact a

theorem of_closed (i : IsClosed I) (f : IsClosed {t | F t}) : ClosedOn I F :=
  i.inter f
end ClosedOn

theorem again_closed (h : P.t₀ = 0) (e : LocalEdge P) (p : 0 < ℓ)
    (a : 0 < x) : ClosedOn (Icc 0 P.t₁) (fun t => x ≤ again e ℓ t) := by
  refine ClosedOn.after p (isClosed_Icc.isClosed_le continuousOn_const (again_cont h p e))
    (fun t ht r => le_of_not_gt fun k => ?_)
  exact a.not_ge (r.trans_eq (((trace h e).crop ht).zero_of_early k))

theorem product_closed (h : P.t₀ = 0) (e : LocalEdge P) (p : 0 < ℓ)
    (a : 0 < x) : ClosedOn (Icc 0 P.t₁) (fun t => x ≤ top e t * again e ℓ t) := by
  refine ClosedOn.after p (isClosed_Icc.isClosed_le continuousOn_const
    (((top_cont h e).mono (Icc_subset_Icc_left p.le)).mul (again_cont h p e)))
    (fun t ht r => le_of_not_gt fun k => ?_)
  have z : again e ℓ t = 0 := ((trace h e).crop ht).zero_of_early k
  rw [z,mul_zero] at r
  exact a.not_ge r

end Passages.Marks
end
end CoulombR12
