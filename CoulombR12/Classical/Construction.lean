import CoulombR12.Classical.Flow
import CoulombR12.Classical.Density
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



variable {T R L : ℝ}
def fieldBound (C R : ℝ) := max 1 (max (cap (liftK scalarK) C R)
  (2 * cap (liftK scalarK) C R))

theorem field {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Reg D C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Reg D (fieldBound C R) (selfField g t) := by
  have c1 := joint hj h.cont (ht.1.trans ht.2)
  unfold Reg at hj
  have a : CompactJet R C T g :=
    ⟨h.pos.trans hl,h.cont,fun s hs z => (h.bd s hs z).trans hl,h.supp⟩
  have hd := (hj t ht).scale
  have hn := zero_le_one.trans hd
  have hcd : C ≤ C*D := le_mul_of_one_le_right a.pos hd
  have b := a.next (fun r hr => (hj r hr).df) c1 (fun r hr => (hj r hr).bd)
  rw [selfField_eq]
  apply reg
  refine ⟨hd,le_max_left ..,a.deriv scalarK (fun r hr => (hj r hr).df) b ht,?_,?_⟩
  · exact fun x => (convolution_bound b _ ht x).trans (le_max_of_le_right (le_max_left ..))
  intro x y
  refine (convolution_lip (Scaled.raiseC b hcd) (liftK scalarK) ht (hj t ht).lip x y).trans ?_
  rw [Scaled.cap_scale,← mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_right ..)) hn) (norm_nonneg _)

open ContinuousLinearMap
def vecBound (C R : ℝ) :=
  max 1 ‖(inl ℝ R3 R3).comp (snd ℝ R3 R3)‖ +
    cost (cost (max 1 ‖fst ℝ R3 R3‖) (fieldBound C R)) (max 1 ‖inr ℝ R3 R3‖)
theorem velocity {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Reg D C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Reg D (vecBound C R) (Box.vector g t) := by
  have e : Box.vector g t = ⇑((inl ℝ R3 R3).comp (snd ℝ R3 R3)) +
      (⇑(inr ℝ R3 R3) ∘ selfField g t ∘ ⇑(fst ℝ R3 R3)) := by
    funext z
    simp [Box.vector]
  rw [e]
  have hd := Bound.scale (hj t ht)
  exact C11.plus (of_good hd (linear _)) (reg (C11.compose (reg (C11.compose (of_good hd (linear _))
    (C11.field h hl hj ht))) (of_good hd (linear _))))



open Box
variable {p : PhasePoint → ℝ}
theorem iterates_good (a : Seed p R L) (hk : K R L*T ≤ 1/2) (hp : Reg D M p)
    (hl : L ≤ C) (hm : M ≤ C) (hc : cost 2 M ≤ C)
    (hw : cost 2 (vecBound C R)*T ≤ 1) (n : ℕ) :
    ∀ t ∈ Icc 0 T, Reg D C (iter a hk n t) := by
  induction n with
  | zero => exact fun _ _ => Bound.mono hp hm
  | succ n ih =>
    intro t ht
    let h : Box R L T (iter a hk n) := (a.seq hk n).property
    have hg := C11.flow_good h ht hk hw (fun r hr => C11.velocity h hl ih hr) 0
      ⟨le_rfl,ht.1.trans ht.2⟩
    have eq : iter a hk (n+1) t = p ∘ (fun x => (h.flow ht).atPhase x 0) := by
      funext x
      change p (h.back t x) = _
      rw [h.back_eq ht]; rfl
    rw [eq]
    exact reg ((C11.compose hg hp).mono hc)



def Regular (p : PhasePoint → ℝ) :=
  Differentiable ℝ p ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ x y, ‖fderiv ℝ p x-fderiv ℝ p y‖ ≤ A*‖x-y‖

theorem normalize (a : Seed p R L) (h : Regular p) : ∃ D, Reg D L p := by
  obtain ⟨hp,A,_,hlip⟩ := h
  have hl := a.l
  have hd : 1 ≤ max 1 A := le_max_left ..
  have hm := (le_max_right 1 A).trans (le_mul_of_one_le_left (zero_le_one.trans hd) hl)
  refine ⟨max 1 A,hd,hl,fun x => (hp x).hasFDerivAt,?_,fun x y =>
    (hlip x y).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩
  intro x
  exact norm_fderiv_le_of_lipschitz ℝ (x₀ := x)
    (show LipschitzWith ⟨L,zero_le_one.trans hl⟩ p from
      LipschitzWith.of_dist_le_mul fun y z => by
        rw [dist_eq_norm,dist_eq_norm]
        exact (a.lip y z).trans (mul_le_mul_of_nonneg_right (show L/2 ≤ L by linarith) (norm_nonneg _)))

def radius (R L : ℝ) :=
  min ((1/2)/K R L) (1/(|cost 2 (vecBound (max L (cost 2 L)) R)|+1))

theorem positive (R L : ℝ) : 0 < radius R L := by
  have h := kp R L
  unfold radius
  positivity

theorem short {s : ℝ} (h : s ≤ radius R L) : K R L*s ≤ 1/2 := by
  rw [mul_comm]
  exact (le_div_iff₀ (kp R L)).mp (h.trans (min_le_left ..))

theorem construct (a : Seed p R L) (h : Regular p) (ht : 0 ≤ T) (he : T ≤ radius R L) :
    ∃ f, Mild p R L T f ∧ ∃ D B, ∀ t ∈ Icc 0 T, Reg D B (f t) := by
  obtain ⟨D,hD⟩ := normalize a h
  let A := max L (cost 2 L)
  let W := cost 2 (vecBound A R)
  have hk := short he
  have hw : W*T ≤ 1 := by
    have h' : T*(|W|+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right ..))
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self W) ht]
  have H := C11.iterates_good a hk hD (C := A) (le_max_left ..) (le_max_left ..) (le_max_right ..) hw
  obtain ⟨f,b,e,r⟩ := a.limit_exists hk
  refine ⟨f,⟨b,e⟩,D,A,fun t hu => ?_⟩
  apply closedReg (u := fun n => iter a hk n t) (fun n => H n t hu)
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact r n t hu x) (vanishes L)

end
end CoulombR12.C11
