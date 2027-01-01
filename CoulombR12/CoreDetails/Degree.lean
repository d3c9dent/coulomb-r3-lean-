import CoulombR12.CoreDetails.Scale

/-! The quotient degree count, with or without a retained root, on the active live-edge type. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoreDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Reduction Reduction.Blocks
variable {V : Type} [Fintype V] {G : SimpleGraph V} {X Y : Finset (Sym2 V)}
    {A J T : G.Subgraph} {w : Sym2 V → ℝ} {N α a b δ : ℝ} {g k m r : ℕ}
attribute [local irreducible] Sync.size

variable {D M : SimpleGraph V}
local instance (priority := high) liveEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)
variable {K : Finset (Live D M)} {i : ℕ} {lo hi : ℕ → ℝ}
    {root : Option M.ConnectedComponent} {base : Option (active K)}
    {x : Live D M}

def null (K : Finset (Live D M)) := K.card + 1 - (active K).card

lemma cost (eq : base.map Subtype.val = root)
    (core : Core left right root K) :
    1 ≤ null K ∧ (exceptional (al (K:=K)) ar base).card ≤ 6*null K := by
  have pos (v : active K) : 1 ≤ deg (al (K:=K)) ar v := by
    rw [active_deg]
    obtain ⟨e,m,t⟩ := active_iff.mp v.property
    exact deg_pos m t
  have lower (v : active K) (n : base ≠ some v) : 2 ≤ deg (al (K:=K)) ar v := by
    rw [active_deg]
    obtain ⟨e,m,t⟩ := active_iff.mp v.property
    refine core e m _ t ?_
    intro h
    rw [←eq] at h
    cases base with
    | none => simp at h
    | some u => exact n (congrArg some (Subtype.ext (Option.some.inj h)))
  have hand' := hand (al (K:=K)) ar
  rw [Fintype.card_coe] at hand'
  have le : (active K).card ≤ K.card := by
    cases e : base with
    | none =>
      have t := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => lower v (by simp [e]))
      rw [hand',Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at t
      omega
    | some v =>
      have t := Finset.sum_le_sum (s:=Finset.univ.erase v)
        (fun u hu => lower u (by rw [e];exact mt Option.some.inj (Ne.symm (Finset.mem_erase.mp hu).1)))
      have h := Finset.sum_erase_add Finset.univ (deg (al (K:=K)) ar) (Finset.mem_univ v)
      rw [hand'] at h
      simp only [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ,Fintype.card_coe] at t
      have := pos v
      omega
  have rank : Fintype.card K + 1 = Fintype.card (active K) + null K := by
    simp only [Fintype.card_coe,null]
    omega
  exact ⟨by unfold null;omega,(exceptional_bound _ _ _ rank lower pos).1⟩

lemma other (eq : base.map Subtype.val = root) (v : active K) (e : base ≠ some v) :
    root ≠ some v.val := by
  rw [←eq]
  cases base with
  | none => simp
  | some u => exact fun h => e (congrArg some (Subtype.ext (Option.some.inj h)))

end
end CoulombR12.CoreDetails
