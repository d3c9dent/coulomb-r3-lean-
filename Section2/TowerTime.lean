import CoulombR3.Section2.TowerSpace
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

variable {T : ℝ} {f : ℝ → X → Y} {g : ℝ → X → Z}
def DT (T : ℝ) (f d : ℝ → X → Y) :=
  ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (d t x) t

def Q : ℕ → ℝ → (ℝ → X → Y) → Prop
  | 0, T, f => ∀ k, S k T f
  | n+1, T, f => (∀ k, S k T f) ∧ ∃ d, DT T f d ∧ Q n T d

theorem Q.space (h : Q n T f) (k : ℕ) : S k T f := by
  cases n with
  | zero => exact h k
  | succ => exact h.1 k

theorem Q.lower (h : Q (n+1) T f) : Q n T f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨a,d,b,c⟩ := h
    exact ⟨a,d,b,ih c⟩

theorem Q.plus {u : ℝ → X → Y} (h : Q n T f) (k : Q n T u) :
    Q n T (fun t x => f t x + u t x) := by
  induction n generalizing f u with
  | zero => exact fun i => (h.space i).plus (k.space i)
  | succ n ih =>
    obtain ⟨a,d,b,c⟩ := h
    obtain ⟨e,v,l,m⟩ := k
    exact ⟨fun i => (a i).plus (e i),_,fun t ht x => (b t ht x).add (l t ht x),ih c m⟩

theorem Q.bil (h : Q n T f) (k : Q n T g) (A : Y →L[ℝ] Z →L[ℝ] W) :
    Q n T (fun t x => A (f t x) (g t x)) := by
  induction n generalizing f g with
  | zero => exact fun i => (h.space i).bil (k.space i) A
  | succ n ih =>
    have p := h.lower
    have q := k.lower
    obtain ⟨a,d,b,c⟩ := h
    obtain ⟨e,v,l,m⟩ := k
    refine ⟨fun i => (a i).bil (e i) A,_,?_,(ih p m).plus (ih c q)⟩
    intro t ht x
    simpa [precompR,precompL] using (A.hasFDerivAt_of_bilinear (b t ht x).hasFDerivAt
      (l t ht x).hasFDerivAt).hasDerivAt

theorem Q.pre (h : Q n T f) (A : Z →L[ℝ] X) (B : Y →L[ℝ] W) :
    Q n T (fun t x => B (f t (A x))) := by
  induction n generalizing f with
  | zero => exact fun i => (h.space i).pre A B
  | succ n ih =>
    obtain ⟨a,d,b,c⟩ := h
    exact ⟨fun i => (a i).pre A B,_,fun t ht x =>
      B.hasFDerivAt.comp_hasDerivAt t (b t ht (A x)),ih c⟩

theorem steady (n : ℕ) {u : X → Y} (hu : ContDiff ℝ ∞ u) :
    Q n T (fun _ => u) := by
  have aux (i : ℕ) {v : X → Y} (h : ContDiff ℝ ∞ v) : S i T (fun _ => v) := by
    clear hu u
    induction i generalizing Y with
    | zero => rw [S]; exact h.continuous.comp_continuousOn continuousOn_snd
    | succ i ih =>
      rw [S]
      exact ⟨h.continuous.comp_continuousOn continuousOn_snd,
        fun _ _ => h.differentiable (by simp),ih (h.fderiv_right (by simp))⟩
  induction n generalizing u with
  | zero => exact fun i => aux i hu
  | succ n ih => exact ⟨fun i => aux i hu,fun _ _ => 0,
      fun t _ x => hasDerivAt_const t (u x),ih contDiff_const⟩
end
end CoulombR3.Section2.Background.Picard.Tower

