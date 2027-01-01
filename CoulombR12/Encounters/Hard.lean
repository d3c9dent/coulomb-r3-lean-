import CoulombR12.Encounters.Local

/-! Hard comparison on a stopped prefix, including automatic control of all secondary peaks. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Encounters
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background Passages Passages.Individual
open scoped RealInnerProductSpace Interval
variable {N : ℕ} {P : GroupSystem N} {i j : Fin N} {T s a b ε c D M : ℝ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Passages.Angles Passages.Marks Passages.Mixed
variable {β γ A C Tbar ψ K b₀ : ℝ} {B : VlasovBackground} {d : Calibration B}
  {p : LocalTestParams} {Λ : Finset ℝ}

def prediction (d : Calibration B) (P : GroupSystem N) (Tbar C₇ R₀ : ℝ) (e : LocalEdge P) :=
  ∀ t ∈ Icc (-Tbar) P.t₁,
  P.r e.left e.right (max t 0) ≤ C₇ * impact e →
  let a := max t 0
  e.initialScale / d.Cq ≤ P.qScale e.left e.right a ∧
  P.qScale e.left e.right a ≤ d.Cq * e.initialScale ∧
  ‖pinY e t‖ + ‖pinV e t‖ ≤ 2 * R₀ * d.Cq * e.initialScale ∧
  let C₁ := 1 + 6 * (R₀ * d.Cq) ^ 2
  let c₁ := (16 * d.Cq ^ 2)⁻¹
  let H := P.N ^ (-(1 / 4 : ℝ))
  ∃ Z : KeplerSolution, Z.T = B.T ∧ Z.N = P.N ∧ Z.z a = (pinY e t + (a-t) • pinV e t) ∧ Z.v a = pinV e t ∧
    (∫ t in (0 : ℝ)..B.T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ C₁ * e.initialScale ∧
    (∫ t in (0 : ℝ)..P.t₁, P.N⁻¹ * ‖coulombK ((P.x e.left t - P.x e.right t)) - coulombK (Z.z t)‖) ≤
      P.N ^ (-(1 / 8 : ℝ)) ∧
    (a + H ≤ B.T →
      (c₁ / (4 * C₁)) * e.initialScale ≤ ‖Z.v (a + H)‖ ∧
      (∫ t in (a + H)..B.T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) ∧
    (H ≤ a →
      (c₁ / (4 * C₁)) * e.initialScale ≤ ‖Z.v (a - H)‖ ∧
      (∫ t in (0 : ℝ)..(a - H), (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H)

theorem high_secondary {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B N Ω}
    {w : Ω} {s : ℝ} (h : Data B S w s P β γ A C Tbar)
    (prior : Before B P Tbar A ψ d.tol Λ)
    (m : Jump d Λ ψ P.N) (tiny : ψ < 1/1000) (n : 3 ≤ N)
    {e : LocalEdge P} (iso : Isolated B e d.tol) (ap : d.Applies e)
    (hw : P.N^(7/10:ℝ) < weight e B.T Tbar A) :
    secondary e (cell B.T B.L0) ≤ 1 := by
  have u := (h.trace n e).1
  have a : P.N^(100*ψ) < e.initialScale * weight e B.T Tbar A := by
    have z := Real.rpow_lt_rpow_of_exponent_lt (show 1 < P.N by linarith [prior.three])
      (show 100*ψ < -(1/3:ℝ) + 7/10 by linarith)
    rw [Real.rpow_add P.hN] at z
    exact z.trans_le (mul_le_mul u hw.le (Real.rpow_pos_of_pos P.hN _).le
      ((Real.rpow_pos_of_pos P.hN _).le.trans u))
  have off : ¬ marked B ψ e := fun v => a.not_ge (prior.marked_bound v).1
  have f := prior.unmarked h.physical iso off ap m
  have l := Real.rpow_le_rpow_of_exponent_le m.one (show ψ/2 ≤ 100*ψ by linarith [m.pos])
  exact (f.first (Or.inl (l.trans_lt a))).trans
    (Real.rpow_le_one_of_one_le_of_nonpos m.one (by linarith [m.pos]))

theorem hard_for (h : Calibration.Supply.{u} d β)
    (f : Fine p ψ) (tiny : ψ < 1/1000) (pp : ∀ ν ∈ Λ, 0 < ν) (m : p.nu ∈ Λ)
    (g : γ < ψ/2) (a : 0 < A) (bp : 0 < Tbar) (bt : Tbar ≤ 1) (c : 0 ≤ C)
    {C₇ : ℝ} (cp : 0 ≤ C₇) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n},
      Prefix.{u} d P β γ A C Tbar ψ Λ p →
      ∀ e : LocalEdge P, P.N^(7/10:ℝ) < weight e B.T Tbar A → prediction d P Tbar C₇ R e := by
  obtain ⟨R,r,N₀,pred⟩ := Calibration.hard h bp bt a cp
  refine ⟨R,r,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ),
    tendsto_natCast_atTop_atTop.eventually (jump_list d f.pos pp),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N₀),
    local_for h f tiny pp m g a bp c] with n n₃ v z l P pref e w
  obtain ⟨Ω,ins,S,y,s,u⟩ := pref.data
  have r := (l pref).1
  have k : 2*p.lam ≤ (7/10:ℝ) := by
    have := p.hlam_lt
    norm_num at this
    linarith
  have hn : 1 ≤ P.N := by linarith [pref.tests.three]
  have iso := r.large e ((Real.rpow_le_rpow_of_exponent_le hn k).trans w.le)
  rw [← u.physical.2.2.2.2.1] at v z
  have ap := h u.physical u.bulk.2.1 e iso
  exact pred u.physical u.bulk.2.1 e iso (high_secondary u pref.tests v tiny n₃ iso ap w)
    z w (r.heavy e w)

/-- Lemma l:hardpredict with all bounds on the pin, the forward and backward tails,
and the whole physical force error. The primitive and secondary bounds are conclusions
of the preceding tests and need not be assumed separately. -/
theorem hardpredict (B : VlasovBackground) (β : ℝ) :
    ∃ d : Calibration B, ∀ {Λ : Finset ℝ} {p : LocalTestParams} {ψ γ A C Tbar C₇ : ℝ},
    Fine p ψ → ψ < 1/1000 → (∀ ν ∈ Λ, 0 < ν) → p.nu ∈ Λ →
    γ < ψ/2 → 0 < A → 0 < Tbar → Tbar ≤ 1 → 0 ≤ C → 0 ≤ C₇ →
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n},
      Prefix.{u} d P β γ A C Tbar ψ Λ p →
      ∀ e : LocalEdge P, P.N^(7/10:ℝ) < weight e B.T Tbar A → prediction d P Tbar C₇ R e := by
  obtain ⟨d,h⟩ := Calibration.exists_uniform.{u} B β
  exact ⟨d,fun {_ _ _ _ _ _ _ _} a b c l g y i t r q => hard_for h a b c l g y i t r q⟩

end
end CoulombR12.Encounters
