import CoulombR12.CycleRate.Circuit

/-! Transfer the negative-time scale constraint through the tree reindexing and remove all branch variables. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion CycleTrim
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleIntegral (amount mult cut inflate toll localFee)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d U S : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}

open CycleDensity (Allows BinFits maxScale)
variable (h : Layout D I) (u v : V)

lemma walk (c : Loop V) {z : I → Spread.PairBin N}
    (l : τ ∈ window c u F C δ b d)
    (x : Allows a T r S z (liftOut (h.reindex u v) τ).1) :
    (∀ i, τ i ∈ Icc (-a) T) ∧ skim c.rim τ ∈ zone F C δ
      (skim c.rim (h.extend u v (pos S z) b)) (skim c.rim (h.extend u v (vel S z) d)) := by
  refine ⟨?_,l.2.1,?_⟩
  · intro i
    by_cases e : i = u
    · subst i; exact l.1
    obtain ⟨j,hj⟩ := (h.reindex u v).surjective ⟨i,e⟩
    rw [← show (h.reindex u v j).val = i from congrArg Subtype.val hj]
    exact (x.2 j).1
  rcases l.2.2 with a | a
  · exact Or.inl a
  have f (i : V) :
      trueTime (h.extend u v (pos S z) b i) (h.extend u v (vel S z) d i) (τ i) := by
    by_cases e : i = u
    · subst i
      rwa [h.extend_root,h.extend_root]
    obtain ⟨j,hj⟩ := (h.reindex u v).surjective ⟨i,e⟩
    rw [← show (h.reindex u v j).val = i from congrArg Subtype.val hj,
      h.extend_at,h.extend_at]
    exact (x.2 j).2
  exact Or.inr (fun i => f i)

lemma scales {z : I → Spread.PairBin N} (l : maxScale S r ≤ Q) (j : Fits N Q b d)
    (f : ∀ i, BinFits N r S (z i)) (i : V) :
    Fits N Q (h.extend u v (pos S z) b i) (h.extend u v (vel S z) d i) := by
  unfold Layout.extend
  split
  next a =>
    let e := f ((h.reindex u v).symm ⟨i,a⟩)
    exact ⟨e.low,e.high.trans l,e.pos,e.vel,e.cap.trans l⟩
  exact j

theorem per_bin (l : 2 ≤ D.dist u v) (a₁ : Input F C δ R Q η K n)
    (ct : Fintype.card V ≤ k) (m : maxScale S r ≤ Q) (j : Fits n Q b d)
    {z : I → Spread.PairBin (n:ℝ)} (f : ∀ i, BinFits n r S (z i)) :
    gross h F (fun _ => 0) u v K (window (roundTrip h.tree u v l) u F C δ b d) b d r S z ≤
      bound a T C R Q k * ENNReal.ofReal ((n:ℝ)^η / δ) := by
  let c := roundTrip h.tree u v l
  have g := scales h u v m j f
  refine (single h F (fun _ => 0) u v l a₁.m window_m z
    (fun i => (g i).pos) (fun i => (g i).vel) (fun i => (g i).cap)
    zone_m (fun _ t w => walk h u v c t w)).trans ?_
  exact (mul_le_mul' (core a₁ c.circ (p:=skim c.rim (h.extend u v (pos S z) b))
    (q:=skim c.rim (h.extend u v (vel S z) d)) (fun i => g i)) le_rfl).trans (uniform c ct _)

end
end CoulombR12.CycleRate
