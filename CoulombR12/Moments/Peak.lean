import CoulombR12.Dates.Theorem
import CoulombR3.Section3.MomentInfo

/-! Both near and outer moments retain the full contribution of secondary encounters. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Moments
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size

abbrev moment (e : LocalEdge P) (V : Set ℝ) (x : ℝ) := PinMoment.first e V x

theorem peak_mass (F : Profile P e.left e.right) :
    amount e (Icc 0 P.t₁) ≤ F.K₃ * F.Dscale := F.law.total.1

lemma height_width (F : Profile P e.left e.right) : F.h*F.Dscale = pulseTheta P.N F.p F.Q := by
  unfold Profile.h Profile.Dscale pulseTheta
  field_simp [P.hN,F.p_pos,F.hQ]

theorem peak_first (F : Profile P e.left e.right)
    (mn : 0 ≤ M) (near : |x-F.tau| ≤ M*F.h) :
    moment e (Icc 0 P.t₁) x ≤
      ((F.c^3)⁻¹+M*F.K₃)*pulseTheta P.N F.p F.Q + F.stop*F.K₃*F.ss := by
  have a : moment e (Icc 0 P.t₁) F.tau ≤
      (F.c^3)⁻¹*pulseTheta P.N F.p F.Q + F.stop*F.K₃*F.ss := by
    simpa only [moment,PinMoment.first,PinMoment.cubic,Repeat.radius,div_eq_mul_inv]
      using F.impulse_moment.2
  have nn : 0 ≤ amount e (Icc 0 P.t₁) :=
    setIntegral_nonneg measurableSet_Icc fun t h => cubic_nonneg F.h0 h
  refine (first_shift e F.h0 measurableSet_Icc (Subset.refl _) _ F.tau).trans
    ((add_le_add a (mul_le_mul near (peak_mass F) nn (mul_nonneg mn F.h_pos.le))).trans_eq ?_)
  rw [←height_width F]
  ring

theorem peak_outer (F : Profile P e.left e.right) (dp : 0 < D) (near : |x-F.tau| ≤ D)
    (me : MeasurableSet E) (sub : E ⊆ Icc 0 P.t₁) (far : ∀ t ∈ E, 2*D ≤ |t-x|)
    (mem : x ∈ Icc 0 P.t₁) :
    moment e E x ≤ 16*(F.c^3)⁻¹*pulseTheta P.N F.p F.Q * F.h / D +
      F.stop*F.K₃*F.ss := by
  let V := {t : ℝ | |t-F.tau| ≤ F.lag}
  have mv : MeasurableSet V :=
    measurableSet_le (continuous_id'.sub continuous_const).abs.measurable measurable_const
  have ext : E ∩ V ⊆ Icc 0 P.t₁ := inter_subset_left.trans sub
  have q := F.hQ
  have h := (F.law.toTrace.compare F.htau (mul_pos q dp) (half_pos F.hc)
    (me.inter mv) ext (fun t ht => by
      have z₁ := far t ht.1
      have z₂ := abs_sub_le t F.tau x
      rw [abs_sub_comm F.tau x] at z₂
      refine le_trans ?_ (F.near t (ext ht) ht.2)
      rw [div_mul_eq_mul_div,mul_div_assoc]
      have dd := mul_le_mul_of_nonneg_left (show D ≤ |t-F.tau| by linarith) q.le
      exact mul_le_mul_of_nonneg_left (by nlinarith [F.p_pos]) F.hc.le)).2.1
  unfold moment PinMoment.first
  rw [←integral_inter_add_sdiff mv (first_int e F.h0 sub x)]
  refine add_le_add ?_ ?_
  · have g := F.law.toTrace.moment_int F.tau
    refine (setIntegral_mono_on (first_int e F.h0 ext x) ((g.mono_set ext).const_mul 2)
      (me.inter mv) (fun t ht => ?_)).trans ?_
    · have b := abs_sub_le t F.tau x
      rw [abs_sub_comm F.tau x] at b
      rw [div_eq_mul_inv,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [far _ ht.1]) (cubic_nonneg F.h0 (ext ht))
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    unfold pulseTheta Profile.h
    have pp := F.p_pos.ne'
    field_simp [F.hc,F.hQ,pp,P.hN]
    ring
  have b := F.law.outside me sub
  rw [mul_assoc F.stop]
  apply le_trans (first_bound e F.h0 (me.diff mv) (sdiff_subset.trans sub) (b:=F.stop) ?_)
  · exact mul_le_mul_of_nonneg_left b (F.law.time.trans F.law.st)
  have z := F.law.st
  exact fun t ht => abs_le.mpr ⟨by linarith [(sub ht.1).1,mem.2],by linarith [(sub ht.1).2,mem.1]⟩

end
end CoulombR12.Moments
