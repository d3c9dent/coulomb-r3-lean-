import CoulombR12.Fork.Duration

/-! Apply the variation partition to two arbitrary tracks, including times to the left of zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b c d x y r p q N C D E μ θ ε : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ}

/-- Bounded velocity variation on the entire signed interval. -/
structure Track (a b D : ℝ) (X : ℝ → PhasePoint) : Prop where
  nn : 0 ≤ D
  cont : Continuous X
  step : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (X t).1 - (X s).1 = ∫ u in s..t, (X u).2
  variation : ∃ A : ℝ → ℝ, ∀ s ∈ Icc a b, A s ∈ Icc 0 D ∧
    ∀ t ∈ Icc a b, s ≤ t → dist (X t).2 (X s).2 ≤ A t - A s

def shift (X : ℝ → PhasePoint) (a t : ℝ) := X (t+a)

lemma Track.shifted (h : Track a b D X) : Track 0 (b-a) D (shift X a) := by
  have m (t : ℝ) (ht : t ∈ Icc 0 (b-a)) : t+a ∈ Icc a b :=
    ⟨le_add_of_nonneg_left ht.1, (le_sub_iff_add_le.mp ht.2)⟩
  refine ⟨h.nn,h.cont.comp (continuous_id.add continuous_const),?_,?_⟩
  · intro s hs t ht
    exact (h.step _ (m s hs) _ (m t ht)).trans
      (intervalIntegral.integral_comp_add_right (fun u => (X u).2) a).symm
  obtain ⟨A,j⟩ := h.variation
  exact ⟨fun t => A (t+a),fun s hs => ⟨(j _ (m s hs)).1,fun t ht e =>
    (j _ (m s hs)).2 _ (m t ht) (add_le_add_left e a)⟩⟩

lemma Track.sub (h : Track a b D X) (k : Track a b E Y) :
    Track a b (D+E) (fun t => X t - Y t) := by
  refine ⟨add_nonneg h.nn k.nn,h.cont.sub k.cont,?_,?_⟩
  · intro s hs t ht
    simp only [Prod.fst_sub,Prod.snd_sub]
    rw [intervalIntegral.integral_sub (h.cont.snd.intervalIntegrable _ _)
      (k.cont.snd.intervalIntegrable _ _),←h.step _ hs _ ht,←k.step _ hs _ ht]
    abel
  obtain ⟨A,i⟩ := h.variation
  obtain ⟨B,j⟩ := k.variation
  refine ⟨fun t => A t+B t,fun s hs =>
    ⟨⟨add_nonneg (i s hs).1.1 (j s hs).1.1,add_le_add (i s hs).1.2 (j s hs).1.2⟩,?_⟩⟩
  intro t ht e
  apply (dist_sub_sub_le (X t).2 (Y t).2 (X s).2 (Y s).2).trans
  exact (add_le_add ((i s hs).2 _ ht e) ((j s hs).2 _ ht e)).trans_eq (by ring)

lemma Track.duration (h : Track a b D X) (k : Track a b E Y)
    (ts : ∀ t ∈ S, t ∈ Icc a b ∧ ‖(X t).1 - (Y t).1‖ ≤ p ∧ r ≤ ‖(X t).2 - (Y t).2‖)
    (pn : 0 ≤ p) (rp : 0 < r) (ru : r ≤ 1) :
    volume S ≤ ENNReal.ofReal (Fork.dwell (D+E)*p/r^2) := by
  have l := (h.sub k).shifted
  let Z := shift (fun t => X t - Y t) a
  have sub : (fun t => t+a) ⁻¹' S ⊆ Fork.visit (b-a) p r (fun t => (Z t).1) (fun t => (Z t).2) := by
    intro t mt
    obtain ⟨⟨lo,hi⟩,xl,vl⟩ := ts (t+a) mt
    exact ⟨⟨by linarith, le_sub_iff_add_le.mpr hi⟩,xl,vl⟩
  obtain ⟨A,i⟩ := l.variation
  rw [← measure_preimage_add_right volume a S]
  exact (measure_mono sub).trans (Fork.duration (A:=A) i l.cont.snd l.step l.nn pn rp ru)

end
end CoulombR12.OneKernel
