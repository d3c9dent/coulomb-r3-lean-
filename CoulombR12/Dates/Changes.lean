import CoulombR12.Dates.Intense

/-! A uniform criterion for arbitrary versus narrow time replacements. Every ordinary high mass or angular edge subject to the stronger condition lies within one time bin. -/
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

open Sync
variable (s : Ready cal u p Λ d M P)
structure Changes (cal : Calibration B) (u : Settings) (p : LocalTestParams) (d N : ℝ) : Prop where
  growth : cost cal u * Real.log N ≤ N^(1/10:ℝ)
  lower : N^(-p.chi) ≤ (u.A * Real.log N)⁻¹ * cal.lower
  fast : p.nu ≤ 10*u.ψ
  slow : d ≤ p.nu

theorem changes (cal : Calibration B) (u : Settings) (p : LocalTestParams)
    (fast : p.nu ≤ 10*u.ψ) (slow : d ≤ p.nu) :
    ∀ᶠ n : ℕ in atTop, Changes cal u p d n := by
  apply tendsto_natCast_atTop_atTop.eventually
  filter_upwards [weak_growth cal u,cal.threshold u.ap p] with N j t
  exact ⟨j,t,fast,slow⟩

variable (z : Changes cal u p d P.N)
include s z

theorem faster (off : ¬marked B u.ψ e) :
    P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale :=
  (Real.rpow_le_rpow_of_exponent_le s.jump.one (add_le_add_right z.fast _)).trans
    (eligible off).le

theorem detectable (off : ¬marked B u.ψ e) (iso : Isolated B e u.ε) (cut : acute B u p e) :
    centred B u e ∧ duration e ≤ P.N^(-(2*p.nu)) := by
  have hn := s.setup.n₃
  have np := s.jump.one
  have nt : 1 < P.N := by linarith
  have q₀ := faster s z off
  have q₁ : P.N^(-(1/3:ℝ)) ≤ e.initialScale :=
    (Real.rpow_le_rpow_of_exponent_le np (le_add_of_nonneg_right p.hnu_pos.le)).trans q₀
  have ap := s.cert e iso
  obtain ⟨F,q,_⟩ := s.cert e iso
  have id : primary e = e.initialScale*F.Wscale := by
    have y : F.Dscale = primary e := by rw [F.peak_eq,q]; rfl
    rw [←y,F.Dscale_eq,q]
  have up : mass B u e ≤ cost cal u * Real.log P.N * F.Wscale := by
    rw [Profile.Wscale,q]
    exact mass_upper u hn ap
  have tw : duration e ≤ P.N^(-(2*p.nu)) := by
    rw [←width_eq F q]
    apply Pins.tight_width np F.p_pos F.hQ (q ▸ q₀)
      (show p.chi ≤ p.nu by unfold LocalTestParams.chi; linarith [p.hnu_pos])
    rcases cut with heavy|ang
    · exact Or.inl (Pins.intense_decay nt F.p_pos F.hQ z.growth (heavy.le.trans up))
    exact Or.inr (by rw [theta_eq F q]; exact ang)
  refine ⟨⟨iso,?_,le_trans ?_ (s.setup.physical s.test e)⟩,tw⟩
  · rw [id]
    have high := Real.rpow_le_one_of_one_le_of_nonpos np (show -u.ψ/100 ≤ 0 by linarith [u.pp])
    rcases cut with heavy|ang
    · exact high.trans ((Real.one_le_rpow np (by norm_num : (0:ℝ) ≤ 4/15)).trans
        (strong_amp P.hN (s.setup.pos e) q₁ (heavy.le.trans up) z.growth F.Wscale_pos))
    rw [←from_weight F q]
    exact high.trans (angular_amp p np q₀ ang)
  change P.N^(-(1/10:ℝ)) ≤ mass B u e
  rcases cut with heavy|ang
  · exact (Real.rpow_le_rpow_of_exponent_le np (by norm_num : -(1/10:ℝ) ≤ 7/10)).trans heavy.le
  have w := cal.lower_bound u.ap u.tp hn e ap
  rw [from_weight F q] at w
  have m := (mul_le_mul_of_nonneg_right z.lower F.Wscale_pos.le).trans w
  rw [Profile.Wscale,q] at m
  simpa only [neg_div] using Pins.angle_mass p nt (s.setup.pos e) F.p_pos q₁ m ang

theorem narrow {x y : ℝ} (off : ¬marked B u.ψ e) (iso : Isolated B e u.ε)
    (cut : acute B u p e) (hx : x ∉ excluded B u p d e) (hy : y ∉ excluded B u p d e) :
    |y-x| < blockLen B.T P.N := by
  obtain ⟨co,w⟩ := detectable s z off iso cut
  have t := (good hx).2.2.1 co
  have v := (good hy).2.2.1 co
  simp only [band,mem_ofPred_eq] at t v
  have b := mul_le_mul_of_nonneg_left w (Real.rpow_nonneg P.hN.le d)
  exact lt_of_le_of_lt (by linarith [abs_sub_le y (centre e) x,abs_sub_comm x (centre e)])
    (s.shift p.nu z.slow)

end
end CoulombR12.Dates
