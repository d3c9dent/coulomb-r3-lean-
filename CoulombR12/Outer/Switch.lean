import CoulombR12.Outer.Passage
import CoulombR12.Outer.Decile

/-! A fixed physical central band carries a uniform multiple of the height divided by A log N and the initial scale. The proof allows a marked root. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Outer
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
variable (s : Ready cal u p Λ d M P) (z : Changes cal u p d P.N)
    {v θ : ℝ} {i₀ j' : Fin n} {F : Profile P i₀ j'}

def centralK (cal : Calibration B) := 1+2*cal.C*cal.Cq
lemma centralK_one (cal : Calibration B) : 1 ≤ centralK cal :=
  le_add_of_nonneg_right (by positivity [cal.Cp,zero_lt_one.trans_le cal.cq])

theorem tiny_support (u : Settings) (app : cal.Applies e) (tiny : P.t₁ ≤ duration e) :
    domain u e ⊆ band e (centralK cal) := by
  obtain ⟨F,q,_,c,w,_⟩ := app
  rw [←width_eq F q] at tiny
  have b := full_prefix F tiny u.Tbar
  rw [c,w,width_eq F q] at b
  exact b

theorem centre_mass (u : Settings) (h : Graph.Setup P) (app : cal.Applies e) :
    (u.A*Real.log P.N)⁻¹ * (cal.lower * pulseAmp P.N (impact e) e.initialScale) ≤
      (physical B u e).real (band e (centralK cal)) := by
  obtain ⟨F,q,_,c,w,t,_⟩ := app
  have m : F.qFactor = cal.qf := by unfold Profile.qFactor Calibration.qf; rw [w]
  have a : F.Wscale = pulseAmp P.N (impact e) e.initialScale := by
    rw [Profile.Wscale,q]; rfl
  have l := log_pos_of_three_le h.n₃
  by_cases g : F.h ≤ P.t₁
  · have sub (x) (_ : x ∈ Icc (0:ℝ) P.t₁) (d : |x-F.tau| ≤ F.h) :
        x ∈ band e (centralK cal) := by
      change |x-F.tau| ≤ centralK cal * duration e
      rw [←width_eq F q]
      exact d.trans (le_mul_of_one_le_left F.h_pos.le (centralK_one cal))
    have k := passage (Tbar:=u.Tbar) F B.hT u.ap h.n₃ g (band_meas ..) sub
    rw [c,m] at k
    rw [←a]
    apply le_trans _ k
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_right ..) F.Wscale_pos.le) (by positivity [u.ap])
  have fl := (h.omega B u e).finite
  have b : domain u e ⊆ band e (centralK cal) := by
    have z := full_prefix F (le_of_not_ge g) u.Tbar
    rw [c,w,width_eq F q] at z
    exact z
  have full : Dates.mass B u e = P.totalWeight e.left e.right B.T u.A :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT u.tp u.ap h.n₃ (F.law.st.trans_eq t)
  have y := F.totalWeight_lower B.hT u.ap h.n₃ (F.law.st.trans_eq t)
  rw [←full,a,c,w,m] at y
  have z := domain_full h B u e
  rw [measureReal_compl (show MeasurableSet (domain u e) from measurableSet_Icc)] at z
  apply le_trans _ (measureReal_mono (μ:=physical B u e) b)
  exact y.trans_eq (sub_eq_zero.mp z)

theorem root_mass (u : Settings) (h : Graph.Setup P) (app : cal.Applies e) :
    (u.A*Real.log P.N)⁻¹ * (cal.lower * (primary e / e.initialScale)) ≤
      (physical B u e).real (band e (centralK cal)) := by
  have c := centre_mass u h app
  obtain ⟨F,q,_⟩ := app
  have eq : primary e = F.Dscale := by rw [F.peak_eq,q]; rfl
  rw [eq,F.Dscale_eq,←q,mul_div_cancel_left₀ _ F.hQ.ne',Profile.Wscale,q]
  exact c


end
end CoulombR12.Outer
