import CoulombR12.PathLaw.Fibre

/-! A characteristic is determined by the phase at time zero. Test this on path space. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Particles
open CoulombR3.Section4.Main (iid SolvesA acceleration motion reference)
open CoulombR3.Section4.Marginal (tv gaps tv_one paths paths_m)
open scoped Interval
variable {n k : ℕ} {T : ℝ} {P : Density T} {Φ : ℝ → PhasePoint → PhasePoint}
    {i j : Fin n} {x y : State n} {f₀ : PhasePoint → ℝ}
open CoulombR3.Section3.Orbit (Seg Path run)
open CoulombR3.Section4.Main (field solvesA)
open CoulombR3.Section4.Marginal (gap_le)

def actual (T : ℝ) (i : Fin n) (x : State n) : Path T PhasePoint :=
  paths T le_rfl x i

lemma actual_m (T : ℝ) (i : Fin n) : Measurable (actual T i) :=
  (measurable_pi_apply i).comp (paths_m T le_rfl)

lemma ref_m (hΦ : Continuous (uncurry Φ)) (T : ℝ) : Measurable (reference hΦ T) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (hΦ.comp (continuous_const.prodMk continuous_id)).measurable

def follows (hΦ : Continuous (uncurry Φ)) (tp : 0 < T) : Set (Path T PhasePoint) :=
  {u | u = reference hΦ T (u ⟨0,le_rfl,tp.le⟩)}

lemma follows_m (hΦ : Continuous (uncurry Φ)) (tp : 0 < T) :
    MeasurableSet (follows hΦ tp) :=
  measurableSet_eq_fun measurable_id
    ((ref_m hΦ T).comp (show Measurable (fun u : Path T PhasePoint => u ⟨0,le_rfl,tp.le⟩) from (continuous_eval_const _).measurable))

lemma acceleration_eq (hΦ : Continuous (uncurry Φ)) (tp : 0 < T)
    (dyn : Main.Dynamics f₀ P Φ) (hx : SolvesA x) (f : actual T i x ∈ follows hΦ tp) :
    acceleration x i = field P.f 0 (x i).1 := by
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,tp.le⟩
  have e (t : ℝ) (ht : t ∈ Icc 0 T) : motion x t i = Φ t (x i) := by
    have q := congrArg (fun u : Path T PhasePoint => u ⟨t,ht⟩)
      (show actual T i x = reference hΦ T (actual T i x ⟨0,hz⟩) from f)
    change run x t i = Φ t (run x 0 i) at q
    rwa [← hx.agrees 0 le_rfl,hx.start,← hx.agrees t ht.1] at q
  have u := uniqueDiffOn_Icc tp 0 hz
  have a := (hx.ode 0 i).hasDerivWithinAt.derivWithin u
  have b := ((dyn.ode 0 hz (x i)).congr_of_mem e hz).derivWithin u
  rw [hx.start] at a
  rw [dyn.start] at b
  exact congrArg Prod.snd (a.symm.trans b)

theorem actual_null (I : C11.Datum) (hΦ : Continuous (uncurry Φ)) (tp : 0 < T)
    (dyn : Main.Dynamics I.p P Φ) (ne : i ≠ j) :
    (iid I.p n).map (actual T i) (follows hΦ tp) = 0 := by
  let _ := I.prob
  rw [Measure.map_apply (actual_m T i) (follows_m hΦ tp)]
  let E := (safe 0 : Set (State n)) ∩ actual T i ⁻¹' follows hΦ tp
  have m : MeasurableSet E :=
    (open_safe 0).measurableSet.inter ((follows_m hΦ tp).preimage (actual_m T i))
  have np := (Nat.zero_le i.val).trans_lt i.isLt
  have z : iid I.p n E = 0 :=
    prescribed ne (fun x => field P.f 0 x.1) E m
      (fun _ h => acceleration_eq hΦ tp dyn (solvesA (by exact_mod_cast np) h.1) h.2)
  refine (measure_congr ?_).trans z
  filter_upwards [Main.almost_sure_motion I n np] with x hx
  have s : x ∈ safe 0 := by
    intro i j h
    have a := hx.collision_free 0 i j h
    rw [hx.start] at a
    exact a
  exact ⟨fun p => ⟨s,p⟩,fun h => h.2⟩

end
end CoulombR12.PathLaw
