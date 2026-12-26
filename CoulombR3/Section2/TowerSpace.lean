import CoulombR3.Section2.TowerPhase
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

def S (k : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (f : ℝ → E → F) : Prop :=
  match k with
  | 0 => ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)
  | m+1 => ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, Differentiable ℝ (f t)) ∧ S m T (fun t => fderiv ℝ (f t))
termination_by k

variable {T : ℝ} {f : ℝ → X → Y} {g : ℝ → X → Z}
theorem S.cont (h : S n T f) : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) := by
  cases n with
  | zero => rwa [S] at h
  | succ => rw [S] at h; exact h.1

theorem S.congr {u : ℝ → X → Y} (h : S n T f) (he : ∀ t ∈ Icc 0 T, f t = u t) :
    S n T u := by
  have hc : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) :=
    h.cont.congr fun p hp => congrFun (he _ hp.1).symm _
  induction n generalizing Y with
  | zero => rwa [S]
  | succ n ih =>
    rw [S] at h ⊢
    refine ⟨hc,fun t ht => he t ht ▸ h.2.1 t ht,?_⟩
    have e : ∀ t ∈ Icc 0 T, fderiv ℝ (f t) = fderiv ℝ (u t) := fun t ht => by rw [he _ ht]
    exact ih h.2.2 e (h.2.2.cont.congr fun p hp => congrFun (e _ hp.1).symm _)

theorem buildS {d : ℝ → X → X →L[ℝ] Y}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ))
    (hd : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (f t) (d t x) x)
    (h : S n T d) : S (n+1) T f := by
  rw [S]
  exact ⟨hc,fun t ht x => (hd t ht x).differentiableAt,
    h.congr fun t ht => funext fun x => (hd t ht x).fderiv.symm⟩

theorem S.lower (h : S (n+1) T f) : S n T f := by
  induction n generalizing Y with
  | zero => rw [S]; exact h.cont
  | succ n ih =>
    rw [S] at h ⊢
    exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem S.plus {u : ℝ → X → Y} (h : S n T f) (k : S n T u) :
    S n T (fun t x => f t x + u t x) := by
  induction n generalizing Y with
  | zero => rw [S]; exact h.cont.add k.cont
  | succ n ih =>
    rw [S] at h k
    exact buildS (h.1.add k.1)
      (fun t ht x => (h.2.1 t ht x).hasFDerivAt.add (k.2.1 t ht x).hasFDerivAt)
      (ih h.2.2 k.2.2)

theorem S.bil (h : S n T f) (k : S n T g) (A : Y →L[ℝ] Z →L[ℝ] W) :
    S n T (fun t x => A (f t x) (g t x)) := by
  induction n generalizing Y Z W with
  | zero => rw [S]; exact (A.continuous.comp_continuousOn h.cont).clm_apply k.cont
  | succ n ih =>
    have a := h.lower
    have b := k.lower
    rw [S] at h k
    exact buildS ((A.continuous.comp_continuousOn h.1).clm_apply k.1)
      (fun t ht x => A.hasFDerivAt_of_bilinear (h.2.1 t ht x).hasFDerivAt (k.2.1 t ht x).hasFDerivAt)
      ((ih a k.2.2 (A.precompR X)).plus (ih h.2.2 b (A.precompL X)))

theorem S.pre (h : S n T f) (A : Z →L[ℝ] X) (B : Y →L[ℝ] W) :
    S n T (fun t x => B (f t (A x))) := by
  induction n generalizing Y W with
  | zero =>
    rw [S]
    exact B.continuous.comp_continuousOn (h.cont.comp (f := fun p : ℝ × Z => (p.1,A p.2))
      (by fun_prop) (fun p hp => ⟨hp.1,trivial⟩))
  | succ n ih =>
    rw [S] at h
    exact buildS (B.continuous.comp_continuousOn (h.1.comp (f := fun p : ℝ × Z => (p.1,A p.2))
      (by fun_prop) (fun p hp => ⟨hp.1,trivial⟩)))
      (fun t ht x => B.hasFDerivAt.comp x ((h.2.1 t ht _).hasFDerivAt.comp x A.hasFDerivAt))
      (ih h.2.2 ((compL ℝ Z Y W B).comp ((compL ℝ Z X Y).flip A)))

theorem J.space [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (h : ∀ t ∈ Icc 0 T, J n D C (f t))
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) : S n T f := by
  induction n generalizing Y C with
  | zero => rwa [S]
  | succ n ih =>
    rw [S]
    exact ⟨hc,fun t ht => (succ.mp (h t ht)).1,
      ih (fun t ht => (succ.mp (h t ht)).2.2) (joint h hc)⟩
end
end CoulombR3.Section2.Background.Picard.Tower
