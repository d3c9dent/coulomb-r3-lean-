import CoulombR12.Moments.Removed

/-! The lower bound on interquartile width needs no height hypothesis. A matched edge has mass strictly above the angular cutoff. -/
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
variable (w : Lane cal u r Λ d M l P)
    (w' : Lane cal u r Λ d M l Q)

def spread (cal : Calibration B) (u : Settings) :=
  ((cal.Cq/cal.c)^2 / min (u.Tbar/cal.H) (cal.c/cal.Cq) +
   ((2/B.T)*cal.H/cal.c^2 + cal.qf*(cal.c^3)⁻¹*(2+Real.log cal.Cq)^2)) / cal.lower

lemma spread_pos (cal : Calibration B) (u : Settings) : 0 < spread cal u := by
  have cq := zero_lt_one.trans_le cal.cq
  have d : 0 < min (u.Tbar/cal.H) (cal.c/cal.Cq) :=
    lt_min (div_pos u.tp cal.hp) (div_pos cal.cp cq)
  unfold spread Calibration.qf
  positivity [cal.cp,cal.hp,cal.lp,B.hT]

def quart (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  edgeQ e B.T u.Tbar u.A P.t₁ (3/4) - edgeQ e B.T u.Tbar u.A P.t₁ (1/4)

lemma quart_pos (s : Graph.Setup P) (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :
    0 ≤ quart B u e :=
  sub_nonneg.mpr ((s.omega B u e).mono P.t₁ (by norm_num))

include w in
theorem quart_width (iso : Isolated B e u.ε) :
    duration e ≤ 2*spread cal u * Real.log P.N^2 * quart B u e := by
  obtain ⟨F,q,f,c,y,t,_,_,v⟩ := w.data.cert _ iso
  have g := w.data.setup
  have eq : Dates.mass B u e = P.totalWeight e.left e.right B.T u.A :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT u.tp u.ap g.n₃ (F.law.st.trans_eq t)
  have b : F.qFactor = cal.qf := by unfold Profile.qFactor Calibration.qf; rw [y]
  have z := F.weightMeasure_density_upper B.hT u.tp u.ap g.n₃ (F.law.st.trans_eq t) v
  dsimp only at z
  rw [←eq,f,c,y,b] at z
  rw [mul_assoc (2:ℝ) (spread cal u),←width_eq F q]
  exact (g.omega B u e).width (show 0 < spread cal u*Real.log P.N^2 by
    positivity [spread_pos cal u,log_pos_of_three_le g.n₃]) F.h_pos z

include w in
theorem high (ang : matched B u (Scales.params r l) e)
    (bound : P.N^(-(Scales.params r l).chi) ≤ (u.A*Real.log P.N)⁻¹*cal.lower) :
    P.N^(1/3-4*(Scales.params r l).chi) < Dates.mass B u e := by
  have np := P.hN
  have a := w.data.floor e
  have b := cal.lower_bound u.ap u.tp w.data.setup.n₃ e (w.data.cert _ ang.1)
  apply lt_of_lt_of_le _ b
  apply lt_of_lt_of_le _ (mul_le_mul bound
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg np.le _) a 2) np.le)
      (pow_le_pow_left₀ (Real.rpow_nonneg np.le _) ang.2 2) (by positivity) (by positivity))
    (by positivity) ((Real.rpow_nonneg np.le _).trans bound))
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast np.le]
  rw [mul_comm P.N,←Real.rpow_add_one np.ne',←Real.rpow_add np,←Real.rpow_add np]
  exact Real.rpow_lt_rpow_of_exponent_lt (by linarith [w.data.setup.n₃])
    (by push_cast; linarith [(Scales.params r l).chi_pos])

lemma above (p : LocalTestParams) : p.lamStar < 1/3-4*p.chi := by
  have l := p.hlamStar_lt
  have c := p.chi_le_ten_neg4
  norm_num at l c
  linarith

end
end CoulombR12.Moments
