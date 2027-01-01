import CoulombR12.Fan.Balls
import CoulombR12.Fan.Pay
import CoulombR12.Returns.Persistence

/-! Two-time persistence on a lag interval. Both signs of the time difference are allowed. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

def band (s d ℓ : ℝ) := {a : ℝ × ℝ | a.1 ∈ Icc 0 s ∧ a.2 ∈ Icc 0 s ∧
  d/2 ≤ |a.2-a.1| ∧ |a.2-a.1| ≤ 2*ℓ}

lemma band_meas (s d ℓ : ℝ) : MeasurableSet (band s d ℓ) :=
  (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
    ((measurableSet_le measurable_const (measurable_snd.sub measurable_fst).abs).inter
      (measurableSet_le (measurable_snd.sub measurable_fst).abs measurable_const)))

lemma band_finite (s d ℓ : ℝ) : (volume.prod volume) (band s d ℓ) ≠ ⊤ := by
  have g : band s d ℓ ⊆ Icc 0 s ×ˢ Icc 0 s := fun _ v => ⟨v.1,v.2.1⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono g)
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne isCompact_Icc.measure_lt_top.ne

theorem band_volume (ht : s ≤ 1) (d : ℝ) (hp : 0 ≤ ℓ) :
    (volume.prod volume).real (band s d ℓ) ≤ 4*ℓ := by
  suffices bound : ∀ y ∈ Icc 0 s, volume.real ((fun x => (x,y)) ⁻¹' band s d ℓ) ≤ 4*ℓ by
    have g := restricted (ν:=volume) (μ:=volume) (band_meas s d ℓ) (measurableSet_Icc (a:=0) (b:=s))
      isCompact_Icc.measure_lt_top.ne (fun _ v => v.2.1) (c:=4*ℓ) bound (band_finite _ _ _)
    refine g.trans ?_
    rw [Real.volume_real_Icc,sub_zero]
    exact mul_le_of_le_one_left (by positivity) (max_le ht zero_le_one)
  · intro y _
    have r : (fun x => (x,y)) ⁻¹' band s d ℓ ⊆ Icc (y-2*ℓ) (y+2*ℓ) := by
      intro x hx
      have a : |y-x| ≤ 2*ℓ := hx.2.2.2
      rw [abs_le] at a
      exact ⟨by linarith,by linarith⟩
    refine (measureReal_mono r isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by positivity)

def swept (R : ℝ) := 2*R+1

lemma persist (hx : Track s b R X) (hy : Track s b R Y) (rn : 0 ≤ R)
    (ht : t ∈ Icc 0 s) (hu : u ∈ Icc 0 s) (l : |u-t| ≤ p)
    (g : dist (Y t).1 (X t).1 ≤ p) :
    dist (Y u).1 (X u).1 ≤ swept R*p := by
  have i := (hx.lip ht hu).trans (mul_le_mul_of_nonneg_left l rn)
  have j := (hy.lip ht hu).trans (mul_le_mul_of_nonneg_left l rn)
  unfold swept
  linarith [dist_triangle4 (Y u).1 (Y t).1 (X t).1 (X u).1,dist_comm (X t).1 (X u).1]

lemma interval (ht : t ∈ Icc 0 s) (pp : 0 < p) (hp : p ≤ s) :
    ∃ I : Set ℝ, volume I ≠ ⊤ ∧ p ≤ volume.real I ∧
      ∀ a ∈ I, a ∈ Icc 0 s ∧ |a-t| ≤ p := by
  let u := min t (s-p)
  refine ⟨Icc u (u+p),isCompact_Icc.measure_lt_top.ne,?_,?_⟩
  · rw [Real.volume_real_Icc]
    exact le_trans (by linarith) (le_max_left ..)
  · intro a ha
    have l := min_le_left t (s-p)
    have r := min_le_right t (s-p)
    have z : t-p ≤ u := le_min (by linarith [ht.1,ht.2]) (by linarith [ht.2])
    have w : 0 ≤ u := le_min ht.1 (sub_nonneg.mpr hp)
    change u ≤ a ∧ a ≤ u+p at ha
    unfold u at *
    exact ⟨⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem rectangle (ht : t ∈ Icc 0 s) (hu : u ∈ Icc 0 s) (l : d ≤ |u-t|)
    (v : |u-t| ≤ ℓ) (m : p ≤ d/4) (hp : 0 < p) :
    ∃ I : Set (ℝ × ℝ), p^2 ≤ (volume.prod volume).real I ∧
      ∀ a ∈ I, a ∈ band s d ℓ ∧ |a.1-t| ≤ p ∧ |a.2-u| ≤ p := by
  have h : p ≤ s := by
    have w : |u-t| ≤ s := abs_le.mpr ⟨by linarith [hu.1,ht.2],by linarith [hu.2,ht.1]⟩
    linarith
  obtain ⟨I,_,i,j⟩ := interval ht hp h
  obtain ⟨J,_,k,r⟩ := interval hu hp h
  refine ⟨I ×ˢ J,?_,?_⟩
  · rw [measureReal_prod_prod,sq]
    exact mul_le_mul i k hp.le measureReal_nonneg
  · rintro ⟨a,b⟩ ⟨g,f⟩
    obtain ⟨ha,ga⟩ := j a g
    obtain ⟨hb,gb⟩ := r b f
    refine ⟨⟨ha,hb,Chart.lag_reduce l ga gb m,?_⟩,ga,gb⟩
    change |b-a| ≤ 2*ℓ
    rw [←Real.dist_eq] at l v ga gb ⊢
    linarith [dist_triangle4 b u t a,dist_comm a t]

end
end CoulombR12.Fan
