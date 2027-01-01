import CoulombR12.RetainedForce.Fixed
import CoulombR12.Outer.Range

/-! The interquartile prescription has mass exactly one half. The measured positive part is no farther from the minimizer and its physical distance is comparable with the minimum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinForceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles Graph
open Passages.Individual (Isolated)
open CoulombR3.Section2.Background
open RetainedForce (keep safe force)
open Asymptotics
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n l : ℕ} {a T t p q c Q M G D C N d H K₀ δ ε s : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {cal : Calibration B} {A : Graph.Settings} {Λ : Finset ℝ} {e : LocalEdge P}
    {f : Profile P e.left e.right} {K : KeplerSolution}

def middle (B : VlasovBackground) (A : Graph.Settings) (e : LocalEdge P) :=
  Dates.core B A e (1/4) (3/4)

theorem amount (u : Graph.Setup P) (B : VlasovBackground) (A : Graph.Settings)
    (e : LocalEdge P) :
    (Dates.physical B A e).real (middle B A e) = Dates.mass B A e / 2 ∧
    middle B A e ⊆ Outer.decile B A e := by
  refine ⟨?_,Outer.nest u B A e (by norm_num) (by norm_num)⟩
  rw [middle,Outer.interval_mass u _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  ring

theorem central (u : Moments.Lane cal A w Λ d M l P) (off : ¬Marks.marked B A.ψ e)
    (iso : Isolated B e A.ε) (high : P.N^(-A.ψ/100) ≤ primary e)
    (wt : P.N^(-(1/10:ℝ)) ≤ Graph.total B A e P.t₁) (time : t ∈ middle B A e) :
    max t 0 ∈ Icc (0:ℝ) P.t₁ ∧
    |max t 0 - centre e| ≤ |t - centre e| ∧
    |t - centre e| ≤ M * duration e ∧
    impact e ≤ P.r e.left e.right (max t 0) ∧
    P.r e.left e.right (max t 0) ≤ cal.C*(1+M)*impact e := by
  have y := Outer.span_band u off iso high wt ((amount u.data.setup B A e).2 time)
  have v := Outer.domain_sub u.data.setup B A e _ _ time
  obtain ⟨f,q,_,c,_⟩ := u.data.cert e iso
  have z : max t 0 ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le v.2 u.data.date.le⟩
  have k : |max t 0 - f.tau| ≤ |t-f.tau| := by
    rcases le_total t 0 with g|g
    · rw [max_eq_right g,abs_of_nonpos (sub_nonpos.mpr f.htau.1),
        abs_of_nonpos (sub_nonpos.mpr (g.trans f.htau.1))]
      linarith only [g]
    rw [max_eq_left g]
  refine ⟨z,k,y,f.minimum _ z,?_⟩
  have i : |t-f.tau| ≤ M * f.h := by rw [width_eq f q];exact y
  have j : f.Q*|max t 0-f.tau| ≤ M*f.p :=
    (mul_le_mul_of_nonneg_left (k.trans i) f.hQ.le).trans_eq (by
      rw [Profile.h,mul_left_comm,mul_div_cancel₀ _ f.hQ.ne'])
  refine (f.spread _ f.htau _ z).trans ?_
  rw [c,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (show f.p + _ ≤ (1+M)*f.p by linarith only [j]) cal.Cp.le

end
end CoulombR12.PinForceDetails
