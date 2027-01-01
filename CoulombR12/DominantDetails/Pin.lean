import CoulombR12.DominantDetails.External
import CoulombR12.Initial.Sample

/-! In the large regime every central reading, even when its date could be negative, must have strictly positive date for a separated initial state. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.DominantDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open LargeDeflection
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}

theorem pin_scale (np : 0 < N) (fast : N^(-η) ≤ Q) (high : N^(1-η) ≤ D) :
    Passages.radius N Q / Real.sqrt D ≤ N^(-1+η:ℝ) := by
  have dp := (Real.rpow_pos_of_pos np _).trans_le high
  rw [div_le_iff₀ (Real.sqrt_pos.mpr dp)]
  refine (radius np fast).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt high) (by positivity))
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul np.le,←Real.rpow_add np]
  exact le_of_eq (by congr 1;ring)

theorem positive_time (S : Threshold W₀ (Initial.law F.extended)) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ) (d M τ : ℝ)
    (cp : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {e : LocalEdge P} {q h : ℝ}
      {y : KeplerVolume.Sample}, PlainJump.Frame F S w cal A Λ d M τ q h e y →
      Initial.separated (history P 0) →
      c*(S.s n)^2 < e.initialScale →
      c*(S.s n)^4*effective P.N e.initialScale < primary e → 0 < y.2.1 := by
  have ep : (0:ℝ) < 1/24 := by norm_num
  filter_upwards [actual S cal w A Λ d M cp ep,
    ((tendsto_rpow_atTop ep).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
      (JumpTest.center cal M)] with n bound C P e q h y fr sep fast high
  have l := bound e fr.reg fr.iso fast high
  by_contra! neg
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have k := fr.close m
  rw [PinMoment.pin,max_eq_right neg,f.relations.1,m.speed,JumpTest.height m] at k
  have r : (n:ℝ)^(-(5/6:ℝ)) ≤ P.r e.left e.right 0 :=
    sep e.left e.right (ne_of_lt e.property.1)
  have p := pin_scale P.hN l.1 l.2.2.2.2.1
  have z : 0 ≤ JumpTest.center cal M := by unfold JumpTest.center; positivity [cal.Cp,fr.mp]
  have u := (r.trans k).trans (mul_le_mul_of_nonneg_left p z)
  rw [←fr.reg.size] at u
  change JumpTest.center cal M ≤ (n:ℝ)^((1:ℝ)/24) at C
  rw [←fr.reg.size] at C
  have b := u.trans (mul_le_mul_of_nonneg_right C (by positivity [P.hN]))
  rw [←Real.rpow_add P.hN] at b
  exact (Real.rpow_lt_rpow_of_exponent_lt (by linarith [fr.reg.setup.n₃] : 1 < P.N)
    (by norm_num : (1:ℝ)/24+(-1+1/24) < -(5/6))).not_ge b

end
end CoulombR12.DominantDetails
