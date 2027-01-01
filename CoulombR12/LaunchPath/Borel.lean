import CoulombR12.LaunchPath.Induct

/-! Measurability with variable endpoints and a terminal admissibility condition propagated through the whole path. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (raw raw_m edge edge_m mass)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E A B : ℝ}
open PairIntegral (sep)

variable (b₀ : Rules F C n) (i j k : Bin n C)

variable {Ω : Type*} [MeasurableSpace Ω] {X U : Ω → PhasePoint} {P : Ω → Test}

lemma three_m (mx : Measurable X) (mw : Measurable U)
    (m : MeasurableSet {u : Ω × PhasePoint × ℝ | P u.1 u.2.1 u.2.2}) :
    Measurable fun w => integrate b₀ i j k (X w) [] (U w) (P w) := by
  let g (w : Ω) (z y : PhasePoint) (s t v : ℝ) :=
    if P w z v then PathTriple.path b₀ i j k (X w) (U w) y z s t v else 0
  have h : Measurable fun l : ((((Ω × PhasePoint) × PhasePoint) × ℝ) × ℝ) × ℝ =>
      g l.1.1.1.1.1 l.1.1.1.1.2 l.1.1.1.2 l.1.1.2 l.1.2 l.2 :=
    Measurable.ite (m.preimage (measurable_fst.fst.fst.fst.fst.prodMk
      (measurable_fst.fst.fst.fst.snd.prodMk measurable_snd)))
      (PathTriple.path_meas b₀ i j k (mx.comp measurable_fst.fst.fst.fst.fst)
        measurable_fst.fst.fst.snd measurable_fst.fst.fst.fst.snd
        (mw.comp measurable_fst.fst.fst.fst.fst)
        measurable_fst.fst.snd measurable_fst.snd measurable_snd) measurable_const
  simp only [integrate,PathTriple.total,PathTriple.phases,PathTriple.slice]
  exact h.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'

lemma integrate_m (l : Bins n C) (mx : Measurable X) (mw : Measurable U)
    (m : MeasurableSet {u : Ω × PhasePoint × ℝ | P u.1 u.2.1 u.2.2}) :
    Measurable fun w => integrate b₀ i j k (X w) l (U w) (P w) := by
  induction l generalizing Ω with
  | nil => exact three_m b₀ i j k mx mw m
  | cons h l ih =>
    let r (w : (Ω × PhasePoint) × ℝ) (y : PhasePoint) (t : ℝ) :=
      admitted b₀ (terminal k l) h y w.1.2 (U w.1.1) t w.2
    have a : MeasurableSet {u : ((Ω × PhasePoint) × ℝ) × PhasePoint × ℝ |
        r u.1 u.2.1 u.2.2} :=
      FreeLaunch.admitted_m b₀ (terminal k l) h measurable_snd.fst measurable_fst.fst.snd
        (mw.comp measurable_fst.fst.fst) measurable_snd.snd measurable_fst.snd
    have e : Measurable fun w : (Ω × PhasePoint) × ℝ =>
        if P w.1.1 w.1.2 w.2 then
          integrate b₀ i j k (X w.1.1) l w.1.2 (r w) * edge F h w.1.2 (U w.1.1) w.2
        else 0 :=
      Measurable.ite (m.preimage (measurable_fst.fst.prodMk
          (measurable_fst.snd.prodMk measurable_snd)))
        ((ih (P:=r) (mx.comp measurable_fst.fst) measurable_fst.snd a).mul
          (edge_m F h measurable_fst.snd (mw.comp measurable_fst.fst) measurable_snd))
        measurable_const
    simp only [integrate]
    exact e.lintegral_prod_right'.lintegral_prod_right'

end
end CoulombR12.LaunchPath
