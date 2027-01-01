import CoulombR12.Angles.Interval
import CoulombR12.Angles.Forward
import CoulombR12.Angles.Uniform

/-! Proposition p:local (b), with one common choice of constants
for the physical system, and the two directions of the interval test. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
namespace Angles
open Profile
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {B : VlasovBackground} {ε β : ℝ}
  {T Tbar A₀ C c Cq L Θ R ℓ N Q ν χ U V : ℝ}


open Individual

structure Conclusion (B : VlasovBackground) (P : GroupSystem k) (ε Tbar A₀ : ℝ)
    (p : LocalTestParams) : Prop where
  matching : IsMatching LocalEdge.Adj {e : LocalEdge P |
    Isolated B e ε ∧ P.N ^ (-p.chi) ≤ angle e}
  adjacent : ∀ e : LocalEdge P, Isolated B e ε → P.N ^ (-p.chi) ≤ angle e →
    ∀ f, e.Adj f → (f.omega B.T Tbar A₀).real univ ≤ P.N ^ p.lamStar
  direct : ∀ e : LocalEdge P, Isolated B e ε → P.N ^ (-p.chi) ≤ angle e →
    P.N ^ (-(1/3:ℝ)+p.nu) ≤ e.initialScale →
    duration e ≤ P.N ^ (-3*p.nu+p.chi) ∧
      (∑ f ∈ e.neighbors, f.localD ({t | |t-centre e| ≤ P.N ^ (-p.nu)/4} ∩
        Icc (-Tbar) B.T)) ≤ P.N ^ (-10*p.chi)
  converse : ∀ (e : LocalEdge P) (a b : ℝ),
    P.N ^ (-(1/3:ℝ)+p.nu) ≤ e.initialScale →
    P.N ^ (1-4*p.chi) * e.initialScale^2 ≤ (e.omega B.T Tbar A₀).real (Icc a b) →
    Isolated B e ε ∧ duration e ≤ P.N ^ (-3*p.nu+3*p.chi) ∧
      (Icc a b ∩ {t | |t-centre e| ≤ P.N ^ (-p.nu)/10}).Nonempty

theorem Calibration.angular (D : Calibration B) (bp : 0 < Tbar) (ap : 0 < A₀)
    (p : LocalTestParams) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k}, N₀ ≤ P.N → P.t₀ = 0 →
      (∀ e : LocalEdge P, P.N ^ (-(1/3:ℝ)) ≤ e.initialScale) →
      (∀ e : LocalEdge P, Isolated B e D.tol → D.Applies e) →
      (∀ e : LocalEdge P, P.N ^ (2*p.lam) ≤ (e.omega B.T Tbar A₀).real univ →
        Isolated B e D.tol) →
      (∀ e : LocalEdge P, Isolated B e D.tol → cap e (cell B.T B.L0) p.nu) →
      NoStrictPhysicalLocalTests P p B.T Tbar A₀ → Conclusion B P D.tol Tbar A₀ p := by
  obtain ⟨x,hx⟩ := local_window B.hT bp ap D.cp D.Cp D.cq D.pos2 D.pos3 p
  obtain ⟨y,hy⟩ := interval B.hT bp ap D.hp D.cp D.Cp D.cq D.tp D.pos2 D.pos3 p
  obtain ⟨z,hz⟩ := eventually_atTop.mp (D.threshold ap p)
  refine ⟨max (max x y) (max z 3),?_⟩
  intro k P h h0 floor supply largeEdge guarded tests
  obtain ⟨⟨xN,yN⟩,zN,n⟩ := (show (x ≤ P.N ∧ y ≤ P.N) ∧ z ≤ P.N ∧ 3 ≤ P.N by
    simpa only [max_le_iff] using h)
  have lower (e : LocalEdge P) (he : Isolated B e D.tol) :=
    D.lower_bound ap bp n e (supply e he)
  obtain ⟨adj,mat,width⟩ := proposition_2_4_local_b LocalEdge.Adj p
    (by linarith : 1 < P.N) (hz P.N zN) (fun e => (e.omega B.T Tbar A₀).real univ)
    LocalEdge.initialScale angle (fun e => Isolated B e D.tol) floor lower tests.deflection
  refine ⟨mat,adj,?_,?_⟩
  · intro e he a q
    obtain ⟨F,f,c,C,cq,t,l,_,_⟩ := supply e he
    obtain ⟨u,v⟩ := constants F t l c
    refine ⟨(exact_width F f).symm.trans_le (width e a q),?_⟩
    exact hx e F xN n (F.law.st.trans_eq t) c C cq f u v (guard F f l (guarded e he))
      tests q ((theta_eq F f).symm ▸ a)
  · intro e a b q mass
    have he := largeEdge e (angle_large p e h0 B.hT n q mass)
    obtain ⟨F,f,c,C,cq,t,l,θ,H⟩ := supply e he
    obtain ⟨u,v⟩ := constants F t l c
    have R : F.p ≤ D.H := (le_div_iff₀ F.hQ |>.mpr
      (mul_le_of_le_one_right F.p_pos.le F.hQ1)).trans H
    obtain ⟨w,j⟩ := hy e F yN n (F.law.st.trans_eq t) c C cq f R u v
      (guard F f l (guarded e he)) θ q mass
    exact ⟨he,(width_eq F f).symm.trans_le w,j⟩

end Angles
end Passages
end
end CoulombR12
