import CoulombR3.Section2.ScaledRestart
/-! The one-derivative version of the phase estimates in §1.1.
The scale D is allowed to depend on the Lipschitz constant of the gradient.
Only C will enter the restart time. -/
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
open CoulombR3.Section2.Background.Picard
namespace CoulombR12.C11
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Jet
variable {C M D : ℝ}

structure Bound (D C : ℝ) (f : X → Y) (d : X → X →L[ℝ] Y) : Prop where
  scale : 1 ≤ D
  pos : 1 ≤ C
  df : ∀ x, HasFDerivAt f (d x) x
  bd : ∀ x, ‖d x‖ ≤ C
  lip : ∀ x y, ‖d x-d y‖ ≤ C*D*‖x-y‖

variable {f : X → Y} {d : X → X →L[ℝ] Y}

theorem Bound.mono (h : Bound D C f d) (e : C ≤ M) : Bound D M f d :=
  ⟨h.scale,h.pos.trans e,h.df,fun x => (h.bd x).trans e,
   fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right e (zero_le_one.trans h.scale)) (norm_nonneg _))⟩

def Reg (D C : ℝ) (f : X → Y) := Bound D C f (fderiv ℝ f)
theorem reg (h : Bound D C f d) : Reg D C f := by
  unfold Reg
  rw [show fderiv ℝ f = d from funext fun x => (h.df x).fderiv]
  exact h

theorem of_good (hd : 1 ≤ D) (h : Good C f) : Reg D C f := by
  unfold Good at h
  exact ⟨hd,h.pos,h.df,h.bd,fun x y => (mean h.dd h.bb x y).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans h.pos) hd)
      (norm_nonneg _))⟩

theorem compose {g : Y → Z} {e : Y → Y →L[ℝ] Z}
    (h : Bound D C f d) (k : Bound D M g e) :
    Bound D (cost C M) (g ∘ f) (fun x => (e (f x)).comp (d x)) := by
  have hc := zero_lt_one.trans_le h.pos
  have hm := zero_lt_one.trans_le k.pos
  have hp := cp h.pos k.pos
  have hd := zero_lt_one.trans_le h.scale
  have le : M*C + M*C*C ≤ cost C M := by
    unfold cost
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨h.scale,hp,fun x => (k.df _).comp x (h.df x),?_,?_⟩
  · intro x
    exact ((e _).opNorm_comp_le _).trans ((mul_le_mul (k.bd _) (h.bd x)
      (norm_nonneg _) hm.le).trans ((le_add_of_nonneg_right (by positivity)).trans le))
  intro x y
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  have de := (k.lip (f x) (f y)).trans
    (mul_le_mul_of_nonneg_left (mean h.df h.bd x y) (by positivity))
  have dd : ‖d x u - d y u‖ ≤ C*D*‖x-y‖*1 := act (h.lip x y) hu.le
  refine (delta (k.bd _) de dd (act (h.bd _) hu.le)).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le hd.le) (norm_nonneg _))

theorem plus {g : X → Y} (hf : Reg D C f) (hg : Reg D M g) : Reg D (C+M) (f+g) := by
  unfold Reg at hf hg
  apply reg
  refine ⟨hf.scale,by linarith [hf.pos,hg.pos],fun x => (hf.df x).add (hg.df x),
    fun x => (norm_add_le ..).trans (add_le_add (hf.bd x) (hg.bd x)),?_⟩
  intro x y
  rw [add_sub_add_comm,add_mul C M,add_mul]
  exact (norm_add_le (fderiv ℝ f x - fderiv ℝ f y) (fderiv ℝ g x - fderiv ℝ g y)).trans
    (add_le_add (hf.lip x y) (hg.lip x y))

section
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem closedReg {u : ℕ → X → Y} (h : ∀ n, Reg D C (u n))
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Reg D C f := by
  unfold Reg at h
  have e : C ≤ C*D := le_mul_of_one_le_right (zero_le_one.trans (h 0).pos) (h 0).scale
  have a := limitD ((h 0).pos.trans e) (Eventually.of_forall fun n => (h n).df)
    (Eventually.of_forall fun n x => ((h n).bd x).trans e)
    (Eventually.of_forall fun n => (h n).lip) ht
  exact ⟨(h 0).scale,(h 0).pos,fun x => (a x).1.hasFDerivAt,
    fun x => le_of_tendsto (a x).2.norm (Eventually.of_forall fun n => (h n).bd x),
    fun x y => le_of_tendsto ((a x).2.sub (a y).2).norm (Eventually.of_forall fun n => (h n).lip x y)⟩

theorem joint {T : ℝ} {u : ℝ → X → Y}
    (h : ∀ t ∈ Icc 0 T, Reg D C (u t)) (hc : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (ht : 0 ≤ T) :
    ContinuousOn (uncurry (fun t => fderiv ℝ (u t))) (Icc 0 T ×ˢ univ) := by
  unfold Reg at h
  have p := h 0 ⟨le_rfl,ht⟩
  have e : C ≤ C*D := le_mul_of_one_le_right (zero_le_one.trans p.pos) p.scale
  exact jointD (p.pos.trans e) (fun r hr => (h r hr).df)
    (fun r hr x => ((h r hr).bd x).trans e) (fun r hr => (h r hr).lip) hc
end

end
end CoulombR12.C11
