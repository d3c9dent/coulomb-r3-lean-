import CoulombR12.Mixed.Stopped

/-! The absolute bound is independent of the weight normalization,
and the decaying bound uses ν₁/5000. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
variable {ψ H A D x y : ℝ} {p₀ : LocalTestParams}
variable {ℓ Q' : ℝ} {touch other : ℝ → Prop} {flag sign : Prop}
    {F : History N s c C r} {G : History N u c C q}

def gain (p : LocalTestParams) (N : ℝ) := N^(-p.nu/5000)
def absolute (K c C : ℝ) := 1 + 2*(K/c)*C^(2:ℝ)*C^(1/4:ℝ)
def amount (K c C : ℝ) := max (K/c*(C+1)+4*K) (12*K)

structure Ready (p : LocalTestParams) (A H ψ c C K N : ℝ) : Prop extends Scale p A H ψ C N where
  hk : 0 ≤ K
  hc : 0 < c
  close : (2*(K/c)*C^(2:ℝ)+4*K)*z p N ≤ gain p N
  far : History.factor K c C * z p N ≤ gain p N
  one_side : amount K c C * z p N ≤ gain p N

theorem ready (p : LocalTestParams) (fine : Fine p ψ) (ha : 0 < A)
    (hh : 0 < H) (hc : 0 < c) (hC : 1 ≤ C) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, Ready p A H ψ c C K N := by
  have step : -p.chi/4 < -p.nu/5000 := by unfold LocalTestParams.chi; linarith [p.hnu_pos]
  have cp := zero_lt_one.trans_le hC
  filter_upwards [powers p fine ha hh hC,
    power step (show 0 ≤ 2*(K/c)*C^(2:ℝ)+4*K by positivity),
    power step (show 0 ≤ History.factor K c C by unfold History.factor; positivity),
    power step (show 0 ≤ amount K c C by unfold amount; positivity)] with N a b d f
  exact ⟨a,hk,hc,b,d,f⟩

namespace Ready
variable (R : Ready p₀ A H ψ c C K N)
include R

theorem cap : gain p₀ N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos R.toScale.one (by linarith [p₀.hnu_pos])

theorem absolute_one : 1 ≤ absolute K c C :=
  le_add_of_nonneg_right (by positivity [R.hk,R.hc,R.toScale.cp])

theorem diffuse (l : v ≤ s) (m : v ≤ u) (v₀ : 0 ≤ v)
    (a : Quiet p₀ N s r) (b : Quiet p₀ N u q) :
    Repeat.cost K N v r q ≤ gain p₀ N := by
  have t := R.toScale
  refine (neither t.pos R.hk v₀ (crop a.reg l) (crop b.reg m) (l.trans a.small)
    (Real.rpow_pos_of_pos t.pos _) t.old.order t.zu (a.diffuse v l) (b.diffuse v m)).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_max_right ..) t.zp.le).trans R.one_side

theorem weak (l : v ≤ s) (m : v ≤ u) (f : Stopped F ψ Q ℓ touch)
    (b : Quiet p₀ N u q) :
    Repeat.cost K N v r q ≤ gain p₀ N := by
  have t := R.toScale
  have d := b.diffuse v m
  have small := d.small.trans (mul_le_mul_of_nonneg_left f.floor (sq_nonneg _))
  have p := (mul_le_mul_of_nonneg_left f.product (sq_nonneg C)).trans t.prod
  exact (F.alternative t.pos R.hk R.hc t.big l (crop b.reg m) t.zp t.zu small
    (Real.rpow_pos_of_pos t.pos _) (Real.rpow_le_one_of_one_le_of_nonpos t.one (by norm_num))
    (Real.rpow_pos_of_pos t.pos _) t.old.order d (t.secondary f.tail).1
    (b.price v m) p).trans R.one_side

theorem light_case (l : v ≤ s) (m : v ≤ u) (f : Stopped F ψ Q ℓ touch)
    (b : Light p₀ N u q) :
    Repeat.cost K N v r q ≤ gain p₀ N := by
  have t := R.toScale
  have i := (b.small v m).trans (mul_le_mul_of_nonneg_left f.floor (sq_nonneg _))
  have h := (mul_le_mul_of_nonneg_left f.tail t.cp.le).trans t.low
  refine (F.single t.pos R.hk R.hc t.big l (crop b.reg m) t.zp t.zu i
    (Real.rpow_pos_of_pos t.pos _) (Real.rpow_le_one_of_one_le_of_nonpos t.one
      (by linarith [p₀.hnu_pos])) h (b.price v m)).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_max_left ..) t.zp.le).trans R.one_side

end Ready
end Passages.Mixed
end
end CoulombR12
