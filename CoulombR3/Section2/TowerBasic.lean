import CoulombR3.Section2.ClassicalInitial
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Tower
variable {C D M : ℝ} {n : ℕ}

def J (n : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D C : ℝ) (f : E → F) : Prop :=
  match n with
  | 0 => ∀ x y, ‖f x-f y‖ ≤ C*‖x-y‖
  | k+1 => Differentiable ℝ f ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ C) ∧ J k D (C*D) (fderiv ℝ f)
termination_by n

variable {f g : X → Y}
theorem base : J 0 D C f ↔ ∀ x y, ‖f x-f y‖ ≤ C*‖x-y‖ := by rw [J]
theorem succ : J (n+1) D C f ↔
    Differentiable ℝ f ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ C) ∧ J n D (C*D) (fderiv ℝ f) := by rw [J]
theorem mk {d : X → X →L[ℝ] Y} (hd : ∀ x, HasFDerivAt f (d x) x)
    (hb : ∀ x, ‖d x‖ ≤ C) (h : J n D (C*D) d) : J (n+1) D C f := by
  rw [succ,show fderiv ℝ f = d from funext fun x => (hd x).fderiv]
  exact ⟨fun x => (hd x).differentiableAt,hb,h⟩

theorem J.lip (h : J n D C f) : ∀ x y, ‖f x-f y‖ ≤ C*‖x-y‖ := by
  cases n with
  | zero => exact base.mp h
  | succ n =>
    obtain ⟨a,b,_⟩ := succ.mp h
    exact Jet.mean (fun x => (a x).hasFDerivAt) b

theorem J.mono (h : J n D C f) (hc : C ≤ M) (hd : 0 ≤ D) : J n D M f := by
  induction n generalizing Y C M with
  | zero => exact base.mpr fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  | succ n ih =>
    obtain ⟨a,b,k⟩ := succ.mp h
    exact succ.mpr ⟨a,fun x => (b x).trans hc,ih k (mul_le_mul_of_nonneg_right hc hd)⟩

theorem J.lower (h : J (n+1) D C f) : J n D C f := by
  induction n generalizing Y C with
  | zero => exact base.mpr h.lip
  | succ n ih =>
    obtain ⟨a,b,k⟩ := succ.mp h
    exact succ.mpr ⟨a,b,ih k⟩

theorem zeroJ (hc : 0 ≤ C) (hd : 0 ≤ D) : J n D C (fun _ : X => (0:Y)) := by
  induction n generalizing Y C with
  | zero => exact base.mpr fun x y => by simpa using mul_nonneg hc (norm_nonneg (x-y))
  | succ n ih =>
    exact mk (fun x : X => hasFDerivAt_const (𝕜 := ℝ) (0:Y) x) (fun x => (norm_zero).le.trans hc)
      (ih (mul_nonneg hc hd))

theorem linear (A : X →L[ℝ] Y) (h : ‖A‖ ≤ C) (hd : 0 ≤ D) : J n D C A := by
  have hc := (norm_nonneg A).trans h
  cases n with
  | zero =>
    apply base.mpr
    intro x y
    rw [← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  | succ n =>
    apply mk (fun x => A.hasFDerivAt) (fun _ => h)
    cases n with
    | zero => exact base.mpr fun x y => by rw [sub_self,norm_zero]; positivity
    | succ n =>
      exact mk (fun x : X => hasFDerivAt_const (𝕜 := ℝ) A x) (fun _ => (norm_zero).le.trans (mul_nonneg hc hd))
        (zeroJ (by positivity) hd)

theorem J.add (h : J n D C f) (k : J n D M g) : J n D (C+M) (f+g) := by
  induction n generalizing Y C M with
  | zero =>
    apply base.mpr
    intro x y
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact (norm_add_le ..).trans (add_le_add (h.lip _ _) (k.lip _ _))
  | succ n ih =>
    obtain ⟨a,b,c⟩ := succ.mp h
    obtain ⟨e,j,l⟩ := succ.mp k
    apply mk (fun x => (a x).hasFDerivAt.add (e x).hasFDerivAt)
      (fun x => (norm_add_le (fderiv ℝ f x) (fderiv ℝ g x)).trans (add_le_add (b x) (j x)))
    rw [add_mul]
    exact ih c l
end Tower
end
end CoulombR3.Section2.Background.Picard
