import CoulombR12.TwoPrefixes.Centres

/-! Cube the two estimates for an ordered pair of impulses to retain the intermediate exponent 1/3 before taking 1/4. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TwoPrefixes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages PulseDetails CoulombR3.Section2.Repeat
variable {n k : ℕ} {P : GroupSystem n} {Q : GroupSystem k}
  {e : LocalEdge P} {f : LocalEdge Q}
  {F : Profile P e.left e.right} {G : Profile Q f.left f.right}
  {B : VlasovBackground} {T Tbar A₀ K L Θ R ℓ H M A β W γ ε s t b d : ℝ}
  {J : Set ℝ} {a : Constants T}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

theorem interpolation {x y u v c m : ℝ} (cp : 0 ≤ c) (up : 0 < u) (vp : 0 < v)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (xy : x ≤ y)
    (first : m ≤ c*(Real.sqrt (x*y)+y)/u) (second : m ≤ c*(Real.sqrt (y*x)+x)/v) :
    m^3 ≤ (2*c)^3 * (x/u) * (y/v)^2 := by
  have l : x ≤ Real.sqrt (x*y) := by
    exact (Real.sqrt_sq xp).symm.trans_le (Real.sqrt_le_sqrt
      (by rw [sq]; exact mul_le_mul_of_nonneg_left xy xp))
  have r : Real.sqrt (x*y) ≤ y := by
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right xy yp)).trans_eq
      (by rw [←sq,Real.sqrt_sq yp])
  have a := first.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add r (le_refl y)) cp) up.le)
  rw [mul_comm y x] at second
  have b := second.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) l) cp) vp.le)
  rcases le_total m 0 with h|h
  · exact ((show Odd (3:ℕ) by decide).pow_nonpos h).trans (by positivity)
  calc
    m^3 = m*m^2 := by ring
    _ ≤ (c*(y+y)/u)*(c*(Real.sqrt (x*y)+Real.sqrt (x*y))/v)^2 := by gcongr
    _ = (c*(2*y)/u)*((c*2)^2*(Real.sqrt (x*y))^2/v^2) := by
      rw [←two_mul,←two_mul,←mul_assoc c 2 (Real.sqrt _),div_pow,mul_pow]
    _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring

theorem third_scalar {x y u v c C d e m : ℝ} (cp : 0 ≤ c) (c1 : 1 ≤ C)
    (up : 0 < u) (vp : 0 < v) (xp : 0 ≤ x) (yp : 0 ≤ y)
    (dx : x ≤ C*d*u) (ey : y ≤ C*e*v) (dc : d ≤ C) (ec : e ≤ C)
    (dn : 0 ≤ d) (en : 0 ≤ e)
    (first : m ≤ c*(Real.sqrt (x*y)+y)/u) (second : m ≤ c*(Real.sqrt (y*x)+x)/v) :
    m ≤ 2*c*C^2*(min d e)^(1/3:ℝ) := by
  have cn := zero_le_one.trans c1
  have mid : 0 ≤ min d e := le_min dn en
  have xc := (div_le_iff₀ up).mpr dx
  have yc := (div_le_iff₀ vp).mpr ey
  have dc' := xc.trans (mul_le_mul_of_nonneg_left dc cn)
  have ec' := yc.trans (mul_le_mul_of_nonneg_left ec cn)
  have mul : x/u*(y/v) ≤ C*C*(C*min d e) := by
    rcases le_total d e with h|h
    · rw [min_eq_left h,mul_comm (x/u)]
      gcongr
    · rw [min_eq_right h]
      gcongr
  have z : m^3 ≤ (2*c)^3*(C*C*(C*min d e))*(C*C) := by
    rcases le_total x y with h|h
    · refine (interpolation cp up vp xp yp h first second).trans ?_
      rw [show (2*c)^3*(x/u)*(y/v)^2 = (2*c)^3*(x/u*(y/v))*(y/v) by ring]
      gcongr
    · refine (interpolation cp vp up yp xp h second first).trans ?_
      rw [show (2*c)^3*(y/v)*(x/u)^2 = (2*c)^3*(x/u*(y/v))*(x/u) by ring]
      gcongr
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [mul_pow,←Real.rpow_mul_natCast mid,show (1/3:ℝ)*↑(3:ℕ)=1 by norm_num,Real.rpow_one]
  refine z.trans ?_
  rw [show (2*c)^3*(C*C*(C*min d e))*(C*C) = (2*c)^3*C^5*min d e by ring,
    mul_pow (2*c) (C^2),←pow_mul]
  gcongr
  norm_num

end
end CoulombR12.TwoPrefixes
