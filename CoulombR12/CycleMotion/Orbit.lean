import CoulombR12.CycleLocal.Orbit
import CoulombR12.Returns.Chart
import CoulombR3.Section3.SpreadChange

/-! Invertible phase evolution and solvability of triangular coordinate systems. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMotion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleLocal
open Spread (stem stem_cut liftOut lift_mp lift_inj Layout)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {S : Finset V}

lemma forward (F : FlowData a T) (H : Force T) (t : ℝ) :
    MeasurePreserving (orbit F.toDensity H t) volume volume ∧ Bijective (orbit F.toDensity H t) := by
  rcases lt_or_ge t 0 with h|h
  · refine ⟨orbit_vol _ _ (h.le.trans F.origin.2),?_⟩
    rw [drift _ _ h]
    have m (t : ℝ) : LeftInverse (Background.shear (-t)) (Background.shear t) := by
      intro z
      simp [Background.shear]
    exact ⟨(m t).injective,(show RightInverse (Background.shear (-t)) (Background.shear t)
      by unfold RightInverse; simpa only [neg_neg] using m (-t)).surjective⟩
  rw [direct _ _ h]
  refine ⟨Chart.go_preserves _ _ _,?_⟩
  let k := Density.clip F.origin.2 t
  rw [show H.go F.toDensity 0 t = H.go F.toDensity 0 k.val by
    funext z
    rw [H.go_eq F.toDensity F.origin k.property,Force.go,dite_eq_left F.origin.2,
      Density.clip_eq _ F.origin]
    rfl]
  have m : LeftInverse (H.go F.toDensity k 0) (H.go F.toDensity 0 k) :=
    fun z => (H.go_comp _ F.origin k.property F.origin z).trans (H.go_self _ F.origin z)
  have n : RightInverse (H.go F.toDensity k 0) (H.go F.toDensity 0 k) :=
    fun z => (H.go_comp _ k.property F.origin k.property z).trans (H.go_self _ k.property z)
  exact ⟨m.injective,n.surjective⟩

lemma lift_surj {X : Type} (b : I ≃ {y : V // y ≠ o}) : Surjective (liftOut (X:=X) b) := by
  rintro ⟨z,w⟩
  refine ⟨fun v => if h : v ≠ o then z (b.symm ⟨v,h⟩) else w,?_⟩
  apply Prod.ext
  · funext j; simp [liftOut,(b j).property]
  simp [liftOut]

lemma outer {r : V → V} (cut : Branches r S) (i : V) (hi : i ∈ S) : r i ≠ i := by
  obtain ⟨j,m,h⟩ := cut {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty _)
  obtain rfl := Finset.mem_singleton.mp m
  simpa using h

theorem onto {X : Type} {f : (V → X) → V → X} (cut : Branches r S)
    (locality : ∀ i ∈ S, ∀ p q, p i = q i → p (r i) = q (r i) → f p i = f q i)
    (slice : ∀ i ∈ S, ∀ p, Surjective (fun u => f (update p i u) i)) :
    Surjective (patch f S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact fun z => ⟨z,by funext i; simp [patch]⟩
    obtain ⟨i,hi,hp⟩ := cut S Finset.Subset.rfl ne
    have sub := Finset.erase_subset i S
    intro z
    obtain ⟨x,hx⟩ := slice i hi z (z i)
    obtain ⟨p,he⟩ := ih _ (Finset.erase_ssubset hi) (fun t h => cut t (h.trans sub))
      (fun j m => locality j (sub m)) (fun j m => slice j (sub m)) (update z i x)
    refine ⟨p,?_⟩
    funext j
    by_cases d : j = i
    · subst j
      rw [patch,ite_eq_left hi]
      refine (locality i hi p (update z i x) ?_ ?_).trans hx
      · simpa [patch] using congrFun he i
      simpa [patch,hp] using congrFun he (r i)
    simpa [patch,d] using congrFun he j

end
end CoulombR12.CycleMotion
