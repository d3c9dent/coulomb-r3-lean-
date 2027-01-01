import CoulombR12.PhysicalClamp.Pointwise

/-! Exact agreement of positions, velocities and accelerations on the entire connected component, on both sides of the measured pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalClamp
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open ClampedField
variable (R : Scale) (h : R.small ≤ 1/4)
    {y v : R3} {σ : ℝ}

open RetainedForce

theorem same (e : K.N = R.n) (m : t ∈ keep K s R.c R.p R.q) :
    pos R h K s t = K.z t ∧ vel R h K s t = K.v t ∧
    field R h K s t = force K s R.c R.p R.q t := by
  have j := seg.mp m
  have sub : uIcc s t ⊆ Icc 0 K.T := fun _ l => (j l).1
  have hs := sub left_mem_uIcc
  let L := 2*(R.slope/R.p^3)
  have nn : 0 ≤ L := by unfold L;positivity [R.slope_pos,R.hp]
  have i := unique (a:=min s t) (b:=max s t) nn left_mem_uIcc
    ((cx R h K s).continuousOn.sub (K.hz_cont.mono sub))
    ((cv R h K s).continuousOn.sub (K.hv_cont.mono sub)) ((cd R h K s).mono sub)
    (fun r hr => position R h hs (sub hr)) (fun r hr => velocity R h hs (sub hr))
    (fun r hr => lipschitz R h e hs (j hr)) t right_mem_uIcc
  have u : pos R h K s t = K.z t := sub_eq_zero.mp i.1
  refine ⟨u,sub_eq_zero.mp i.2,?_⟩
  rw [matched R h hs (sub right_mem_uIcc),u,on_shell R e (j right_mem_uIcc),at_date m]

end
end CoulombR12.PhysicalClamp
