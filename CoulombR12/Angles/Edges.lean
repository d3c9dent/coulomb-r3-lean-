import CoulombR12.Angles.Peaks
import CoulombR12.Passages.Large

/-! Geometric quantities are attached to the edge, independently of
the proof of isolation or the parameter in the angle list. -/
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


def centre (e : LocalEdge P) := first (P.r e.left e.right) P.t₁
def impact (e : LocalEdge P) := P.r e.left e.right (centre e)
def duration (e : LocalEdge P) := impact e / e.initialScale
def angle (e : LocalEdge P) := pulseTheta P.N (impact e) e.initialScale
def primary (e : LocalEdge P) := peak P.N e.initialScale (P.r e.left e.right) P.t₁
def secondary (e : LocalEdge P) (ℓ : ℝ) := second P.N e.initialScale (P.r e.left e.right) P.t₁ ℓ

def cap (e : LocalEdge P) (ℓ ν : ℝ) :=
  P.N ^ (2 * ν) < primary e → secondary e ℓ ≤ P.N ^ (-3 * ν / 2)

theorem guard {e : LocalEdge P} (F : Profile P e.left e.right)
    (q : F.Q = e.initialScale) (l : F.lag = ℓ) (g : cap e ℓ ν) : Guard F ν := by
  unfold Guard Dscale ss
  rw [q,l]
  exact g

theorem from_weight {e : LocalEdge P} (F : Profile P e.left e.right)
    (q : F.Q = e.initialScale) : P.N * e.initialScale^2 * angle e ^ 2 = F.Wscale := by
  unfold angle
  rw [← q]
  change P.N * F.Q^2 * pulseTheta P.N F.p F.Q ^ 2 = F.Wscale
  unfold pulseTheta Profile.Wscale pulseAmp
  field_simp [P.hN,F.hQ,F.p_pos]

theorem width_eq {e : LocalEdge P} (F : Profile P e.left e.right)
    (q : F.Q = e.initialScale) : F.h = duration e := by
  unfold Profile.h
  rw [q]
  rfl

theorem theta_eq {e : LocalEdge P} (F : Profile P e.left e.right)
    (q : F.Q = e.initialScale) : pulseTheta P.N F.p F.Q = angle e := by
  rw [q]
  rfl

theorem exact_width {e : LocalEdge P} (F : Profile P e.left e.right)
    (q : F.Q = e.initialScale) :
    (P.N * e.initialScale ^ 3 * angle e)⁻¹ = duration e := by
  rw [← theta_eq F q,← width_eq F q,← q]
  unfold Profile.h pulseTheta
  field_simp [P.hN.ne',F.hQ.ne',F.p_pos.ne']

theorem constants (F : Profile P i j) (tc : F.stop = T) (l : F.lag = ℓ) (cc : F.c = c) :
    F.K₂ = 2 * cost T ℓ c 2 ∧ F.K₃ = cost T ℓ c 3 := by
  unfold K₂ K₃
  rw [tc,l,cc]
  exact ⟨rfl,rfl⟩

theorem angle_large (params : LocalTestParams) (e : LocalEdge P)
    (h0 : P.t₀ = 0) (hT : 0 < T) (hN3 : 3 ≤ P.N)
    (hfast : P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale) {E : Set ℝ}
    (hmass : P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 ≤
      (e.omega T Tbar A₀).real E) :
    P.N ^ (2 * params.lam) ≤ (e.omega T Tbar A₀).real univ := by
  have hN1 : 1 ≤ P.N := by linarith
  let : IsFiniteMeasure (e.omega T Tbar A₀) :=
    ⟨lt_top_iff_ne_top.2 (e.omega_finite h0 hT hN3)⟩
  have hpow : P.N ^ (2 * params.lam) ≤ P.N ^ (1 / 3 + 2 * params.nu - 4 * params.chi) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hl := params.hlam_lt
    norm_num at hl
    unfold LocalTestParams.chi
    linarith [params.hnu_pos]
  refine hpow.trans ((le_trans ?_ hmass).trans (measureReal_mono (subset_univ _)))
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg P.hN.le _) hfast 2) (Real.rpow_nonneg P.hN.le _))
  rw [← Real.rpow_natCast, ← Real.rpow_mul P.hN.le, ← Real.rpow_add P.hN]
  congr 1
  norm_num
  ring

end Angles
end Passages
end
end CoulombR12
