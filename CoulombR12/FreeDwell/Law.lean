import CoulombR12.FreeDwell.Duration

/-! The full unforced W test. Support and duration can be read at any fixed earlier or later date. -/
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

def window (F : FlowData a T) (C p q : ℝ) (x y : PhasePoint) :=
  {t | coast F t x-coast F t y ∈ Lag.box (C*p) (C*q)}

def W (F : FlowData a T) (C p q : ℝ) (x y : PhasePoint) :=
  ∫⁻ t in Icc (-a) T, atom C p q (coast F t x - coast F t y)

lemma coast_m (F : FlowData a T) : Measurable (uncurry (coast F)) :=
  CycleLocal.orbit_m F.toDensity 0

lemma coast_fixed (F : FlowData a T) (t : ℝ) : Measurable (coast F t) :=
  (coast_m F).comp (measurable_const.prodMk measurable_id)

lemma W_m (F : FlowData a T) (C p q : ℝ) :
    Measurable (uncurry (W F C p q)) := by
  have m : Measurable fun z : (PhasePoint × PhasePoint) × ℝ =>
      atom C p q (coast F z.2 z.1.1 - coast F z.2 z.1.2) :=
    (atom_m ..).comp (((coast_m F).comp (measurable_snd.prodMk measurable_fst.fst)).sub
      ((coast_m F).comp (measurable_snd.prodMk measurable_fst.snd)))
  exact m.lintegral_prod_right'

lemma window_m (F : FlowData a T) (C p q : ℝ) (x y : PhasePoint) :
    MeasurableSet (window F C p q x y) :=
  (measurableSet_closedBall.prod measurableSet_closedBall).preimage
    (((coast_m F).comp (measurable_id.prodMk measurable_const)).sub
      ((coast_m F).comp (measurable_id.prodMk measurable_const)))

lemma W_eq (F : FlowData a T) (C p q : ℝ) (x y : PhasePoint) :
    W F C p q x y =
      ENNReal.ofReal ((p^3*q)⁻¹) * volume (window F C p q x y ∩ Icc (-a) T) := by
  have j : (fun t => atom C p q (coast F t x-coast F t y)) =
      (window F C p q x y).indicator (fun _ => ENNReal.ofReal ((p^3*q)⁻¹)) := by
    funext t
    by_cases k : t ∈ window F C p q x y
    · rw [indicator_of_mem k,atom]
      exact indicator_of_mem (show coast F t x-coast F t y ∈ Lag.box (C*p) (C*q) from k) _
    rw [indicator_of_notMem k,atom]
    exact indicator_of_notMem (show coast F t x-coast F t y ∉ Lag.box (C*p) (C*q) from k) _
  rw [W,j,lintegral_indicator (window_m ..),Measure.restrict_restrict
    (window_m ..),setLIntegral_const]

lemma reflects (F : FlowData a T) (C p q : ℝ) (x y : PhasePoint) :
    W F C p q x y = W F C p q y x := by
  have g : window F C p q x y = window F C p q y x := by
    ext t
    simp only [window,mem_ofPred_eq,Lag.box_mem,Prod.fst_sub,Prod.snd_sub]
    rw [norm_sub_rev,norm_sub_rev (coast F t x).2]
  rw [W_eq,W_eq F _ _ _ y,g]

def extent (F : FlowData a T) (C q : ℝ) := coeff F * (C^2*q)

lemma support (hs : s ∈ Icc (-a) T) (cp : 1 ≤ C) (up : p ≤ C*q) (qp : 0 < q)
    (paid : W F C p q x y ≠ 0) :
    size F s x y ≤ extent F C q := by
  have h : (window F C p q x y ∩ Icc (-a) T).Nonempty := by
    by_contra! l
    simp [W_eq,l] at paid
  obtain ⟨t,k,r⟩ := h
  have c := zero_lt_one.trans_le cp
  have g := Lag.box_mem.mp k
  refine (transfer r hs).trans (mul_le_mul_of_nonneg_left ?_ (pos F).le)
  rw [size,Prod.norm_def,sq,mul_assoc]
  exact max_le (g.1.trans (mul_le_mul_of_nonneg_left up c.le))
    (g.2.trans (le_mul_of_one_le_left (by positivity) cp))

def factor (F : FlowData a T) (C p q : ℝ) := (p^3*q)⁻¹ * (duration F * (C*p))

lemma factor_pos (F : FlowData a T) (cp : 0 < C) (pp : 0 < p) (qp : 0 < q) :
    0 < factor F C p q := by unfold factor;positivity [duration_pos F]

lemma bill (hs : s ∈ Icc (-a) T) (cp : 0 < C) (pp : 0 < p) (qp : 0 < q)
    (dp : 0 < size F s x y) :
    W F C p q x y ≤ ENNReal.ofReal (factor F C p q / size F s x y) := by
  have j := visit (p:=C*p) (I:=window F C p q x y ∩ Icc (-a) T) hs dp (by positivity)
    (fun t h => ⟨h.2,(Lag.box_mem.mp h.1).1⟩)
  rw [W_eq,factor,mul_div_assoc,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right j _

end
end CoulombR12.FreeDwell
