import CoulombR12.FreeDwell.Tube

/-! Formula launch:crudeW at fixed endpoint phases. The first time can also be integrated over an arbitrary measurable strip. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeDwell
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast gain gp travel_bound)
open ShortFlow (path slope path_eq)
open OneKernel (Track)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T s t l r d p q u v C E D L R K : ℝ} {F : FlowData a T}
  {x y z w : PhasePoint} {I : Set ℝ}

def constant (F : FlowData a T) (C : ℝ) :=
  duration F * unitBallVolumeR3 * (2*Real.pi) * coeff F^2 * C^8

lemma constant_pos (F : FlowData a T) (cn : 0 < C) : 0 < constant F C := by
  unfold constant
  positivity [duration_pos F,TwoChords.unitBallVolumeR3_pos,pos F]

lemma amount_eq (F : FlowData a T) (C : ℝ)
    (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u) :
    amount F C p q r u = constant F C * ((r⁻¹)^2 * u/q) := by
  unfold amount factor extent constant
  field_simp

def inner (F : FlowData a T) (C p q r u : ℝ) (x z : PhasePoint) (s : ℝ) :=
  ∫⁻ y, atom C p q (coast F s x-coast F s y) * W F C r u y z

lemma fubini (g : PhasePoint → ℝ → ℝ≥0∞) (f : PhasePoint → ℝ≥0∞)
    (h : Measurable (uncurry g)) (m : Measurable f) (I : Set ℝ) :
    (∫⁻ y, (∫⁻ s in I, g y s) * f y) =
      ∫⁻ s in I, ∫⁻ y, g y s * f y := by
  have k : Measurable (uncurry fun y s => g y s * f y) := h.mul (m.comp measurable_fst)
  have e (y : PhasePoint) : (∫⁻ s in I, g y s) * f y = ∫⁻ s in I, g y s * f y :=
    (lintegral_mul_const _ (h.of_uncurry_left (x:=y))).symm
  simp_rw [e]
  exact lintegral_lintegral_swap (f:=fun y s => g y s * f y) k.aemeasurable

set_option maxHeartbeats 180000 in
lemma first_m (F : FlowData a T) (C p q : ℝ) (x : PhasePoint) :
    Measurable (uncurry fun (y : PhasePoint) (s : ℝ) =>
      atom C p q (coast F s x - coast F s y)) := by
  let f : PhasePoint × ℝ → ℝ × PhasePoint := fun t => (t.2,x)
  let k : PhasePoint × ℝ → ℝ × PhasePoint := fun t => (t.2,t.1)
  have m : Measurable f := measurable_snd.prodMk measurable_const
  have l : Measurable k := measurable_snd.prodMk measurable_fst
  exact (atom_m C p q).comp (((coast_m F).comp m).sub ((coast_m F).comp l))

set_option maxHeartbeats 180000 in
lemma second_m (F : FlowData a T) (C p q : ℝ) (z : PhasePoint) :
    Measurable (fun y => W F C p q y z) := (W_m F C p q).of_uncurry_right

set_option maxHeartbeats 180000 in
lemma swap (F : FlowData a T) (C p q r u : ℝ) (x z : PhasePoint) :
    (∫⁻ y, W F C p q x y * W F C r u y z) =
      ∫⁻ s in Icc (-a) T, inner F C p q r u x z s := by
  have l := fubini _ _ (first_m F C p q x) (second_m F C r u z) (Icc (-a) T)
  unfold inner
  simp only [W] at l ⊢
  exact l

lemma on_set (F : FlowData a T) (sub : I ⊆ Icc (-a) T) (x z : PhasePoint)
    (cp : 1 ≤ C) (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u)
    (b : r ≤ C*u) :
    (∫⁻ s in I, inner F C p q r u x z s) ≤
      ENNReal.ofReal (constant F C * ((r⁻¹)^2*u/q)) * volume I := by
  have h := amount_eq F C pp qp rp up
  rw [←h,←setLIntegral_const]
  refine setLIntegral_mono measurable_const ?_
  intro s hs
  exact slice (sub hs) cp pp qp rp up b _ _

def full (F : FlowData a T) (C : ℝ) := constant F C * (T- -a)

theorem crudeW (F : FlowData a T) (x z : PhasePoint)
    (cp : 1 ≤ C) (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u)
    (b : r ≤ C*u) :
    (∫⁻ y, W F C p q x y * W F C r u y z) ≤
      ENNReal.ofReal (full F C * ((r⁻¹)^2*u/q)) := by
  have k := constant_pos F (zero_lt_one.trans_le cp)
  rw [swap]
  refine (on_set F (Subset.rfl) x z cp pp qp rp up b).trans_eq ?_
  rw [Real.volume_Icc,←ENNReal.ofReal_mul (by positivity),full]
  congr 1
  ring

lemma product (bp : 0 < d) (qp : 0 < q) (rp : 0 < r) (up : 0 < u)
    (h : d ≤ r*u) :
    (r⁻¹)^2*u/q ≤ (d⁻¹)^2*u^3/q := by
  have g := pow_le_pow_left₀ bp.le h 2
  field_simp
  exact g.trans_eq (by ring)

end
end CoulombR12.FreeDwell
