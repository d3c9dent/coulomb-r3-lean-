import CoulombR12.Launch.Prefix

/-! Fine and conditional coarse tests on the true sample. The coarse
estimate at a stopping time requires the tree condition in a left
neighbourhood. No conclusion is drawn at an isolated equality. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace LaunchTest
open Returns Exceptional
variable {T R s t u a d p q r A c η δ L C D b : ℝ} {P : Density T} {K K' : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {Z X Y : Curve} {n m : ℕ} {z : PhasePoint}
attribute [local irreducible] Density.move


open CoulombR3.Section2.Particles CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free safe_track)

def actual (tn : 0 ≤ T) (i : Fin m) (x : Free m) : Curve where
  toFun a := (track T x.val (Density.clip tn a) i).1
  continuous_toFun := ((continuous_apply i).comp
    ((track T x.val).continuous.comp (Density.clip_cont tn))).fst

lemma actual_apply (tn : 0 ≤ T) (i : Fin m) (x : Free m) (ht : t ∈ Icc 0 T) :
    actual tn i x t = (run x.val t i).1 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by intro e; subst m; exact i.elim0)
  change (track T x.val (Density.clip tn t) i).1 = _
  rw [Density.clip_eq tn ht,track_apply mp x.property]

lemma actual_cont (tn : 0 ≤ T) (i : Fin m) : Continuous (actual tn i) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by intro e; subst m; exact i.elim0)
  apply ContinuousMap.continuous_of_continuous_uncurry
  have g := ((safe_track mp tn).comp (continuous_fst (Y:=ℝ))).eval
    ((Density.clip_cont tn).comp continuous_snd)
  exact ((continuous_apply i).comp g).fst

theorem sample_closed (P : Density T) (tn : 0 ≤ T) (i : Fin m) (k : Range K L)
    (dn : 0 ≤ D) (n : ℕ) (d p A : ℝ) :
    IsClosed {y : Free m × ℝ | A ≤ test P K L d D n p (actual tn i y.1) y.2} :=
  upperSemicontinuous_iff_isClosed_preimage.mp (upper P k dn d n p
    ((actual_cont tn i).comp continuous_fst) continuous_snd) A

def stops (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ)
    (p q A : ℝ) (X : Curve) (tree : Set ℝ) :=
  {s | A ≤ test P K L d D n p X s ∨
    (s ∈ tree ∧ A ≤ test P K L d D n q X s)}

variable {tree : Set ℝ}

lemma stops_closed (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ)
    (p q A : ℝ) (X : Curve) (h : IsClosed tree) :
    IsClosed (stops P K L d D n p q A X tree) :=
  (isClosed_le continuous_const (continuous ..)).union
    (h.inter (isClosed_le continuous_const (continuous ..)))

lemma zero_clear (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ)
    (p q : ℝ) (X : Curve) (tree : Set ℝ) (h : 0 < A) :
    0 ∉ stops P K L d D n p q A X tree := by simp [stops,initial,not_le_of_gt h]

theorem stopped (sn : 0 ≤ s) (ap : 0 < A)
    (h : ∀ u ∈ Ico 0 s, u ∉ stops P K L d D n p q A X tree) :
    test P K L d D n p X s ≤ A ∧
      (s ∈ closure (Ico 0 s ∩ tree) → test P K L d D n q X s ≤ A) := by
  constructor
  · rcases sn.eq_or_lt with e|e
    · rw [←e,initial]
      exact ap.le
    have m : Ico (0:ℝ) s ⊆ {u | test P K L d D n p X u ≤ A} :=
      fun u hu => le_of_not_ge fun i => h u hu (Or.inl i)
    have g := closure_minimal m (isClosed_le (continuous ..) continuous_const)
    rw [closure_Ico e.ne] at g
    exact g (right_mem_Icc.mpr sn)
  · have m : Ico (0:ℝ) s ∩ tree ⊆ {u | test P K L d D n q X u ≤ A} :=
      fun u hu => le_of_not_ge fun i => h u hu.1 (Or.inr ⟨hu.2,i⟩)
    exact fun v => closure_minimal m (isClosed_le (continuous ..) continuous_const) v

end LaunchTest
end
end CoulombR12
