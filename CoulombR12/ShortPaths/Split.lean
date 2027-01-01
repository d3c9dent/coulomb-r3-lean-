import CoulombR12.ShortPaths.Chain

/-! Every closed hit path either has a light edge or admits a simultaneous choice of large speed-bin tests. Only a null set of initial phases is excluded. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open PathProduct ScalePaths

def allHits (B : IntervalBackground) (s b : ℝ) (X Y : ℝ → PhasePoint) (k : ℕ) :=
  {z : PathProduct.Sample k | ∀ j : Fin (k+1),
    ∃ t ∈ Icc 0 s, fanHitScore b (edge B X Y z j.castSucc t) (edge B X Y z j.succ t) ≤ 4*b}

def splitEvent (B : IntervalBackground) (s b R : ℝ) (X Y : ℝ → PhasePoint)
    (Q : ι → ℝ) (k : ℕ) :=
  classEvent B (Icc 0 s) (FanDetails.C₃ B R) b (pos X) (vel X) (pos Y) (vel Y)
    (fun (a : Fin (k+1) → ι) j => b / Q (a j))
    (fun a j => Q (a j)) (fun _ _ => false) (someLight B s b R X Y Q k)

lemma guard_all (hs : s ∈ Icc 0 B.T) (hb : 0 < b) (hR : B.C0 + B.Emax ≤ R)
    (x : Track s b R X) (y : Track s b R Y) {z : PathProduct.Sample k}
    (hz : ∀ i, ‖(z i).1‖ + ‖(z i).2‖ ≤ B.C0) (j : Fin (k+2)) :
    guardSpeed s R (edge B X Y z j) := by
  unfold edge fanWordPhase
  cases j using Fin.lastCases with
  | last => rw [Fin.snoc_last];exact y.speed
  | cast j =>
    rw [Fin.snoc_castSucc]
    cases j using Fin.cases with
    | zero => rw [Fin.cons_zero];exact x.speed
    | succ i => rw [Fin.cons_succ];exact (movable hs hb hR (hz i)).speed

theorem split (hs : s ∈ Icc 0 B.T) (hb : 0 < b) (hR : B.C0 + B.Emax ≤ R)
    (x : Track s b R X) (y : Track s b R Y) (Q : ι → ℝ) :
    (law B k).real (allHits B s b X Y k) ≤ (law B k).real (splitEvent B s b R X Y Q k) := by
  refine ENNReal.toReal_mono (measure_ne_top (law B k) _) (measure_mono_ae ?_)
  have p : ∀ᵐ z ∂law B k, ∀ i, ‖(z i).1‖ + ‖(z i).2‖ ≤ B.C0 :=
    ae_iff.mpr (fan_word_bad_support B.toVlasovBackground k)
  filter_upwards [p] with z hz h
  have guard := guard_all hs hb hR x y hz
  have m (j : Fin (k+1)) : met s b R (edge B X Y z j.castSucc) (edge B X Y z j.succ) := by
    obtain ⟨t,ht,v⟩ := h j
    exact ⟨guard _,guard _,t,ht,by linarith only [v,hb]⟩
  by_cases a : z ∈ someLight B s b R X Y Q k
  · exact Or.inl a
  have large (j : Fin (k+1)) : ∃ i, ENNReal.ofReal ((b^2)⁻¹) ≤ atom B s b R (Q i)
      (edge B X Y z j.castSucc) (edge B X Y z j.succ) := by
    by_contra! r
    exact a ⟨m,j,m j,r⟩
  choose i hi using large
  refine Or.inr (mem_iUnion.mpr ⟨i,?_⟩)
  intro j
  exact (hi j).trans_eq (same hs.2 j)

end
end CoulombR12.ShortPaths
