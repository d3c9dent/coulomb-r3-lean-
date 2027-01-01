import CoulombR12.ShortFlow.Direction

/-! A single short span depending on the field, the scale constants and a bound on the length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortFlow
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {i j : R3}

def charge (F : FlowData a T) (C D : ℝ) :=
  rate F C * D * C^2 * (gain F+1)

structure Room (F : FlowData a T) (C : ℝ) (m : ℕ) (D : ℝ) : Prop where
  cp : 1 ≤ C
  dp : 0 < D
  unit : D ≤ 1
  short : D ≤ Local.localTime F.M
  acc : (1+F.M)*D ≤ 1/2
  tiny : gain F*D ≤ 1/4
  sum : m*charge F C D ≤ 1/4

theorem exists_room (F : FlowData a T) (cp : 1 ≤ C) (m : ℕ) :
    ∃ D, Room F C m D := by
  have h : ∀ᶠ D : ℝ in 𝓝 (0:ℝ),
      D < 1 ∧ D < Local.localTime F.M ∧ (1+F.M)*D < 1/2 ∧
        gain F*D < 1/4 ∧ m*charge F C D < 1/4 := by
    have l (f : ℝ → ℝ) (c : Continuous f) (u : ℝ) (p : f 0 < u) :
        ∀ᶠ D : ℝ in 𝓝 (0:ℝ), f D < u := c.continuousAt.eventually (gt_mem_nhds p)
    exact (gt_mem_nhds zero_lt_one : ∀ᶠ D in 𝓝 (0:ℝ), D < 1).and
      ((gt_mem_nhds (Local.localTime_pos F.pos) : ∀ᶠ D in 𝓝 (0:ℝ), D < Local.localTime F.M).and
        ((l (fun d => (1+F.M)*d) (by fun_prop) _ (by norm_num)).and
          ((l (fun d => gain F*d) (by fun_prop) _ (by norm_num)).and
            (l (fun d => m*charge F C d) (by unfold charge;fun_prop) _ (by norm_num [charge])))))
  obtain ⟨D,dp,u,i,j,k,b⟩ := ((show ∀ᶠ D : ℝ in 𝓝[>] (0:ℝ), 0 < D from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨D,cp,dp,u.le,i.le,j.le,k.le,b.le⟩

variable (a₀ : Room F C m D)
include a₀

lemma Room.nn : 0 ≤ charge F C D := by
  have p := rate_nn F a₀.cp
  have h := gp F
  have d := a₀.dp
  unfold charge
  positivity

lemma Room.limit (l : n ≤ m) (pu : 0 ≤ u) :
    n * charge F C D * u ≤ 1/4 * u :=
  mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) a₀.nn).trans a₀.sum) pu

lemma Room.each (h : Step F C p q s t L) (d : |t-s| ≤ D)
    (wide : L ≤ u*C^2)
    (l : coast F s x-coast F s y ∈ box (C*p) (C*q))
    (same : coast F s x-coast F s y = coast F s z-coast F s w)
    (large : ‖coast F t y - coast F t w‖ ≤ (gain F+1)*‖i‖) :
    ‖(coast F t x-coast F t z)-(coast F t y-coast F t w)‖ ≤
      charge F C D * u * ‖i‖ := by
  have mp : 0 ≤ F.M := F.pos
  have lp := h.pp.trans_le h.space
  have rp := rate_nn F h.cp
  have dp := a₀.dp
  have gp₀ := gp F
  have up := lp.trans_le wide
  refine (h.conjugate ((mul_le_mul_of_nonneg_left d (by positivity)).trans a₀.acc) l same).trans ?_
  calc
    _ ≤ rate F C * D * (u*C^2) * ((gain F+1)*‖i‖) := by gcongr
    _ = _ := by unfold charge;ring

end
end CoulombR12.ShortFlow
