import CoulombR12.Outer.Main
import CoulombR12.Dates.Changes

/-! The cycle cutoff makes the averaged impulse uniformly small relative to the true mass, including at a low-height edge. -/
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

lemma fraction (p₀ : 1 ≤ N) (sp : 0 < x) (qp : 0 < y) (h : a ≤ 1/10)
    (w : N^(-a) ≤ θ*pulseAmp N x y) (c : θ ≤ N^(1/10:ℝ)) :
    x*y ≤ N^(-(1/3:ℝ)) := by
  have np := zero_lt_one.trans_le p₀
  have u : 0 < pulseAmp N x y := by unfold pulseAmp; positivity
  have l := w.trans (mul_le_mul_of_nonneg_right c u.le)
  rw [pulseAmp,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at l
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < N^(-a)*N by positivity)
  refine (le_trans (b:=N^(1/10:ℝ)) (by convert l using 1; ring) ?_)
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add_one np.ne',←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le p₀ (by push_cast; linarith)

def inner (B : VlasovBackground) (e : LocalEdge P) (x : ℝ) :=
  {t | |t-centre e| ≤ cell B.T B.L0/x}

lemma inner_meas (B : VlasovBackground) (e : LocalEdge P) (x : ℝ) :
    MeasurableSet (inner B e x) :=
  measurableSet_le (continuous_id.sub continuous_const).abs.measurable measurable_const

include s z

theorem slight (iso : Isolated B e u.ε) (h : a ≤ 1/10)
    (weight : P.N^(-a) ≤ Dates.mass B u e) :
    impact e * e.initialScale ≤ P.N^(-(1/3:ℝ)) := by
  obtain ⟨F,q,_⟩ := s.cert e iso
  exact fraction s.jump.one F.p_pos (q ▸ F.hQ) h
    (weight.trans (mass_upper u s.setup.n₃ (s.cert e iso))) z.growth

theorem local_tail (iso : Isolated B e u.ε) (h : a ≤ 1/10)
    (weight : P.N^(-a) ≤ Dates.mass B u e) :
    (physical B u e).real ((band e M)ᶜ ∩ inner B e 4) ≤ Dates.mass B u e/100 := by
  obtain ⟨F,q,f,c,w,t,g,_,_⟩ := s.cert e iso
  obtain ⟨i,_⟩ := constants F t g f
  have hn := s.setup.n₃
  have nn := log_pos_of_three_le hn
  have sub := main_tail F B.hT u.tp u.ap hn (F.law.st.trans_eq t) s.paid.fixed
  have zeq : (band e M)ᶜ ∩ inner B e 4 = ringSet F M := by
    ext x
    simp only [band,inner,ringSet,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,width_eq F q,g,not_le]
    rfl
  have full : Dates.mass B u e = P.totalWeight e.left e.right B.T u.A :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT u.tp u.ap hn (F.law.st.trans_eq t)
  have eq : F.qFactor = cal.qf := by unfold Profile.qFactor Calibration.qf; rw [w]
  dsimp only at sub
  rw [zeq]
  apply sub.trans
  rw [w,f,c,eq,i,←full,q,show F.p = impact e from rfl]
  have av := (mul_le_mul_of_nonneg_left (slight s z iso h weight)
    (mul_nonneg (costs cal).2.1 nn.le)).trans s.paid.avg
  change (tailCost cal * (M^2)⁻¹ + averageCost cal * Real.log P.N *
    (impact e * e.initialScale)) * _ ≤ _
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  unfold Dates.margin at av
  linarith only [s.paid.paid,av,s.paid.tiny]


end
end CoulombR12.Outer
