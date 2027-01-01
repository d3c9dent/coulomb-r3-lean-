import CoulombR12.Mixed.Physical
import CoulombR12.Mixed.Compare

/-! Realization of the two branches for the individual remainder
criterion and the matching of p:local. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed.Inputs
open CoulombR3.Section2.Repeat Angles
variable {n : ℕ} {P : GroupSystem n} (e : LocalEdge P)
    {A H C ψ Tbar β : ℝ} {p : LocalTestParams} {B : VlasovBackground} {D : Calibration B}

def size (D : Calibration B) : ℝ := max 1 (max D.theta (max D.K2 D.K3))
theorem size_one (D : Calibration B) : 1 ≤ size D := le_max_left ..

def flagged (e : LocalEdge P) (D : Calibration B) (p : LocalTestParams) :=
  Individual.Isolated B e D.tol ∧ P.N^(-p.chi) ≤ angle e

structure Facts (e : LocalEdge P) (ψ ℓ : ℝ) (touch : ℝ → Prop) : Prop where
  cap : secondary e ℓ ≤ P.N^(-ψ/40)
  product : primary e * secondary e ℓ ≤ P.N^(ψ/1000)
  place : 1 < primary e →
    primary e * remote P.t₁ ℓ (secondary e ℓ) ≤ P.N^(-4*(ψ/1000)) ∨ touch (centre e)

variable {touch : ℝ → Prop}
theorem classified (sc : Scale p A H ψ (size D) P.N) (h0 : P.t₀ = 0)
    (ht : P.t₁ ≤ B.T) (bt : 0 < Tbar) (ha : 0 < A) (hh : 0 < H) (bt1 : Tbar ≤ 1)
    (tr : Amount e B A H) (floor : P.N ^ (-(1/3:ℝ)) ≤ e.initialScale)
    (cl : Angles.Local B P D.tol Tbar A p)
    (profile : Individual.Isolated B e D.tol → D.Applies e)
    (ok : Individual.Isolated B e D.tol → Facts e ψ (cell B.T B.L0) touch) :
    Classified p P.N P.t₁ D.c (size D) ψ e.initialScale (cell B.T B.L0) (Repeat.radius e)
      touch (flagged e D p) := by
  rcases cl.classes e with iso|w
  · left
    obtain ⟨F,q,c,_,_,t,l,θ,_⟩ := profile iso
    have z := ok iso
    have upper : max D.theta (max D.K2 D.K3) ≤ size D := le_max_right ..
    have uu := (le_max_right ..).trans upper
    obtain ⟨u,v⟩ := constants F t l c
    have k2 : F.K₂ ≤ size D := (show F.K₂ = D.K2 from u).le.trans ((le_max_left ..).trans uu)
    have k3 : F.K₃ ≤ size D := (show F.K₃ = D.K3 from v).le.trans ((le_max_right ..).trans uu)
    have cap : pulseTheta P.N F.p F.Q ≤ size D := θ.trans ((le_max_left ..).trans upper)
    let J := history F cap k2 k3 (ht.trans B.hT_le_one)
    have he : F.Dscale = primary e := by rw [F.peak_eq,q]; rfl
    have de : F.ss = secondary e (cell B.T B.L0) := by unfold Profile.ss; rw [l,q]; rfl
    have hb : F.Dscale * remote P.t₁ F.lag F.ss ≤ P.N^(ψ/1000) :=
      (mul_le_mul_of_nonneg_left (remote_le F.hss).2 F.Dscale_pos.le).trans (by
        rw [he,de]; exact z.product)
    rw [← c]
    refine ⟨J,⟨q,l,(by change _ ≤ F.Q; rw [q]; exact floor),?_,hb,?_⟩,
      fun m => ⟨iso,m.trans_eq (theta_eq F q)⟩⟩
    · exact (remote_le F.hss).2.trans (de.le.trans z.cap)
    · intro h
      have d := z.place (h.trans_eq he)
      rw [← he,← de,← l] at d
      exact d
  · exact Or.inr (quiet e sc h0 ht bt ha hh bt1 tr w)
end Passages.Mixed.Inputs
end
end CoulombR12
