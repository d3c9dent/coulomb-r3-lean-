import CoulombR12.AngleDetails.Uniform
import CoulombR12.AngleDetails.Threshold

/-! The Hν/4 central interval captures strictly more than the interval threshold, by subtraction of the Hν/10 tail from the full physical mass. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AngleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {N Q θ A B C D c x y z t M T Tbar R L W ε d w U V : ℝ}
set_option synthInstance.maxSize 8192

theorem window (p : LocalTestParams) {Cq : ℝ}
    (tp : 0 < T) (tbp : 0 < Tbar) (ap : 0 < A)
    (cp : 0 < c) (Cp : 0 < C) (hCq : 1 ≤ Cq) (up : 0 < U) (vp : 0 < V)
    (R θ : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P)
      (F : Profile P e.left e.right),
      P.N = n → P.t₁ ≤ T → F.c = c → F.C = C → F.Cq = Cq → F.K₂ = U → F.K₃ = V →
      F.p ≤ R → pulseTheta P.N F.p F.Q ≤ θ →
      P.N ^ (-(1/3:ℝ)+p.nu) ≤ F.Q →
      P.N ^ (-p.chi) ≤ pulseTheta P.N F.p F.Q → Guard F p.nu →
      let tail := (e.omega T Tbar A).real {t | P.N^(-p.nu)/10 < |t-F.tau|}
      let J := {t | |t-F.tau| ≤ P.N^(-p.nu)/4} ∩ Icc (-Tbar) T
      let w := (e.omega T Tbar A).real univ
      max (P.N^(1-p.rhoStar)*F.Q^2) (P.N^p.lamStar) < P.N^(1-3*p.chi)*F.Q^2 ∧
      P.N^(1-3*p.chi)*F.Q^2 < w ∧ P.N^(1-4*p.chi)*F.Q^2 < w - tail ∧
      w - tail ≤ (e.omega T Tbar A).real J := by
  let q := Cq*(1+Real.log Cq)^2
  let K := min ((4*C^2*Cq^2)⁻¹) (((8*C^3)*q)⁻¹)
  have qp : 0 < q := by unfold q; positivity [Real.log_nonneg hCq,zero_lt_one.trans_le hCq]
  have kp : 0 < K := by unfold K; exact lt_min (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop (3:ℝ),gain p ap kp,
    uniform p tp tbp ap cp Cp hCq up vp R θ zero_lt_one] with n hn g tail
    k P e F eq st lc lC lq lu lv pr cap speed theta guard
  subst n
  have n1 : 1 ≤ P.N := by linarith
  have lower : P.N^(-(1/3:ℝ)) ≤ F.Q := (Real.rpow_le_rpow_of_exponent_le n1
    (le_add_of_nonneg_right p.hnu_pos.le)).trans speed
  have f : F.qFactor = q := by unfold Profile.qFactor q; rw [lq]
  have h := F.totalWeight_lower tp ap hn st
  rw [lC,lq,f,scale] at h
  have w : (e.omega T Tbar A).real univ = P.totalWeight e.left e.right T A :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep tp tbp ap hn st
  rw [← w] at h
  obtain ⟨a,b,twice⟩ := g _ _ _ lower theta h
  have angle : P.N^(-(3*p.chi)) ≤ pulseTheta P.N F.p F.Q :=
    (Real.rpow_le_rpow_of_exponent_le n1 (by linarith [p.chi_pos] :
      -(3*p.chi) ≤ -p.chi)).trans theta
  have ht : (e.omega T Tbar A).real {t | P.N^(-p.nu)/10 < |t-F.tau|} <
      P.N^(1-4*p.chi)*F.Q^2 := by
    simpa only [one_mul,LocalEdge.omega] using tail F rfl st lc lC lq lu lv pr cap speed angle guard
  refine ⟨a,b,by linarith only [twice,ht],?_⟩
  refine (e.centralMass_ge_total_sub_tail F.h0 tp tbp ap hn st
    (D:=P.N^(-p.nu)/10) (τ:=F.tau)).trans ?_
  let : IsFiniteMeasure (e.omega T Tbar A) := ⟨(e.omega_finite F.h0 tp hn).lt_top⟩
  refine measureReal_mono ?_
  intro t ht
  exact ⟨le_trans ht.1 (show P.N^(-p.nu)/10 ≤ P.N^(-p.nu)/4 by linarith [Real.rpow_nonneg P.hN.le (-p.nu)]),ht.2⟩

end
end CoulombR12.AngleDetails
