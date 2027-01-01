import CoulombR12.Dates.Ready

/-! A common growth bound, and lower peak estimates from high mass or a detectable angle. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
variable {n g k i j m : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I H : Full n}
    {X : Pins.Graphs n} {a₀ s₀ : ℕ → ℝ}
    {E : Sym2 (Fin n) → Set ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size

open Angles Individual Extraction
variable {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {Tbar A₀ C ℓ R Q v w θ γ η c₁ c₂ : ℝ}
    {i j : Fin n} {F : Profile P i j}
    {m₀ : ℕ} {μ : Measure ℝ} {U : Set ℝ}
variable (h : Graph.Setup P)

def cost (cal : Calibration B) (u : Settings) :=
  ((cal.Cq/cal.c)^2+(2/B.T)*cal.K2*cal.H+cal.qf*cal.K3*(2+Real.log cal.Cq)^2)/u.A

theorem weak_growth (cal : Calibration B) (u : Settings) :
    ∀ᶠ N : ℝ in atTop, cost cal u * Real.log N ≤ N ^ (1/10:ℝ) := by
  have c : 0 < cost cal u := by
    unfold cost Calibration.qf
    positivity [B.hT,cal.pos2,cal.pos3,cal.hp,zero_lt_one.trans_le cal.cq,cal.cp,u.ap]
  filter_upwards [eventually_log_lt_power (by norm_num : (0:ℝ) < 1/10) c] with N h
  exact h.le

theorem mass_upper (u : Settings) (hn : 3 ≤ P.N) (app : cal.Applies e) :
    mass B u e ≤ cost cal u * Real.log P.N * pulseAmp P.N (impact e) e.initialScale := by
  obtain ⟨F,q,f,_,w,t,g,_,hf⟩ := app
  obtain ⟨i,j⟩ := constants F t g f
  have b : F.p ≤ cal.H :=
    (le_div_self F.p_pos.le F.hQ F.hQ1).trans hf
  have a : mass B u e = P.totalWeight e.left e.right B.T u.A :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT u.tp u.ap hn (F.law.st.trans_eq t)
  have eq : F.qFactor = cal.qf := by unfold Profile.qFactor Calibration.qf; rw [w]
  rw [a]
  apply (F.totalWeight_upper B.hT u.ap hn (F.law.st.trans_eq t) b).trans_eq
  rw [eq,w,f,i,j,Profile.Wscale,q,cost,Calibration.K2,Calibration.K3,show F.p = impact e from rfl]
  ring

def acute (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (e : LocalEdge P) :=
  P.N^(7/10:ℝ) < mass B u e ∨ P.N^(-p.chi) ≤ angle e

lemma strong_amp (np : 0 < N) (q : 0 < Q) (q₀ : N^(-(1/3:ℝ)) ≤ Q)
    (w : N^(7/10:ℝ) ≤ θ*v) (s : θ ≤ N^(1/10:ℝ)) (vp : 0 < v) :
    N^(4/15:ℝ) ≤ Q*v := by
  have z : N^(3/5:ℝ) ≤ v := by
    rw [show (3/5:ℝ)=7/10-1/10 by norm_num,Real.rpow_sub np,
      div_le_iff₀ (Real.rpow_pos_of_pos np _),mul_comm]
    exact w.trans (mul_le_mul_of_nonneg_right s vp.le)
  rw [show (4/15:ℝ)= -(1/3:ℝ)+3/5 by norm_num,Real.rpow_add np]
  exact mul_le_mul q₀ z (Real.rpow_nonneg np.le _) q.le

lemma angular_amp (p : LocalTestParams) (np : 1 ≤ N)
    (q : N^(-(1/3:ℝ)+p.nu) ≤ Q) (a : N^(-p.chi) ≤ θ) :
    1 ≤ Q * (N * Q^2 * θ^2) := by
  have pos := zero_lt_one.trans_le np
  have l := mul_le_mul (cube pos q) (pow_le_pow_left₀ (Real.rpow_nonneg pos.le _) a 2)
    (sq_nonneg _) (mul_nonneg pos.le (pow_nonneg ((Real.rpow_nonneg pos.le _).trans q) _))
  rw [←Real.rpow_mul_natCast pos.le,←Real.rpow_add pos] at l
  refine (Real.one_le_rpow np ?_).trans (l.trans_eq (by ring))
  unfold LocalTestParams.chi
  push_cast
  linarith [p.hnu_pos]

end
end CoulombR12.Dates
