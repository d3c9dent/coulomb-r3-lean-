import CoulombR12.AnchorPath.Family
import CoulombR12.Probe.Short
import CoulombR12.Fork.Duration

/-! The departure of a bounded-variation parent from its free flight is controlled by one increasing real function. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SlowLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
open scoped Interval
attribute [local irreducible] Density.move
variable {T a b t s u C D r p N R δ B : ℝ} {P : Density T}
    {v w : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {A : ℝ → ℝ}

def rate (P : Density T) (D : ℝ) := D + (D + P.M*T) + P.M
def extent (P : Density T) (D : ℝ) := D + rate P D*T
def tick (P : Density T) (D : ℝ) (A : ℝ → ℝ) (t : ℝ) := A t + rate P D*t

lemma rate_nn (P : Density T) (tn : 0 ≤ T) (dn : 0 ≤ D) : 0 ≤ rate P D := by
  unfold rate
  positivity [P.m_nonneg]

lemma extent_nn (P : Density T) (tn : 0 ≤ T) (dn : 0 ≤ D) : 0 ≤ extent P D :=
  add_nonneg dn (mul_nonneg (rate_nn P tn dn) tn)

def Follows (P : Density T) (Y : ℝ → PhasePoint) (D : ℝ) (A : ℝ → ℝ) :=
  (∀ s ∈ Icc 0 T, |A s| ≤ extent P D) ∧
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → dist (P.move s t (Y s)) (Y t) ≤ A t - A s

lemma speed (h : Fork.Parent T D Y) : Branch.Speed (fun s => (Y s).1) T D := by
  intro t ht s hs
  rw [h.step s hs t ht]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    fun u hu => h.speed u (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hu))

lemma clock (P : Density T) (h : Fork.Parent T D Y) : ∃ A, Follows P Y D A := by
  obtain ⟨A,k⟩ := h.budget
  refine ⟨tick P D A,?_,?_⟩
  · intro a ha
    have b := (k a ha).1
    have c := rate_nn P (ha.1.trans ha.2) h.nn
    rw [tick,abs_of_nonneg (add_nonneg b.1 (mul_nonneg c ha.1))]
    exact add_le_add b.2 (mul_le_mul_of_nonneg_left ha.2 c)
  intro s hs t ht st
  have f := P.pos_dist hs hs ht (h.speed _ hs)
  rw [P.move_self hs] at f
  have v := P.vel_dist hs ht (Y s)
  have a := (k s hs).2 _ ht st
  have x := speed h s hs t ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr st)] at x
  rw [abs_of_nonneg (sub_nonneg.mpr st)] at v f
  rw [←dist_eq_norm] at x
  have g := (dist_triangle ..).trans (add_le_add f x)
  have j := (dist_triangle ..).trans (add_le_add v (le_of_eq_of_le (dist_comm ..) a))
  have pn := P.m_nonneg
  have dn := h.nn
  have o := hs.1.trans hs.2
  have l : A s ≤ A t := sub_nonneg.mp (dist_nonneg.trans a)
  rw [Prod.dist_eq,tick,tick,rate]
  exact max_le (g.trans (by nlinarith only [l,mul_nonneg pn (sub_nonneg.mpr st)]))
    (j.trans (by nlinarith only [mul_nonneg dn (sub_nonneg.mpr st),mul_nonneg (mul_nonneg pn o) (sub_nonneg.mpr st)]))

end
end CoulombR12.SlowLaunch
