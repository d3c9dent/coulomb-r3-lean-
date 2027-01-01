import CoulombR12.Marks.Prepare

/-! Lemma transfer:mix, with both angular matchings and the same
absolute constant for all positive weight normalizations. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {Λ : Finset ℝ} {ν ε x : ℝ}
variable {p₀ : LocalTestParams}
open Mixed
universe u

def moment (K : ℝ) {P' : GroupSystem n} (e : LocalEdge P) (f : LocalEdge P') :=
  Repeat.cost K P.N (min P.t₁ P'.t₁) (Repeat.radius e) (Repeat.radius f)

def matching (cal : Calibration B) (P : GroupSystem n) (p : LocalTestParams) :=
  {e : LocalEdge P | Inputs.flagged e cal p}

variable {P' : GroupSystem n}

structure Transfer (cal : Calibration B) (P P' : GroupSystem n) (Tbar A ψ K b ε : ℝ)
    (p : LocalTestParams) : Prop where
  left : IsMatching LocalEdge.Adj (matching cal P p)
  right : IsMatching LocalEdge.Adj (matching cal P' p)
  light : ∀ e : LocalEdge P, ∀ f : LocalEdge P', ¬marked B ψ e → ¬marked B ψ f →
    weight e B.T Tbar A ≤ P.N^b + P.N^(2*ε) →
    weight f B.T Tbar A ≤ P'.N^b + P'.N^(2*ε) →
    moment K e f ≤ P.N^(-p.nu/5000)
  shared : ∀ e : LocalEdge P, ∀ f : LocalEdge P', ¬marked B ψ e →
    start P e.left = start P' f.left → start P e.right = start P' f.right →
    moment K e f ≤ absolute K cal.c (Inputs.size cal) ∧
      (¬(e ∈ matching cal P p ∧ f ∈ matching cal P' p) → moment K e f ≤ P.N^(-p.nu/5000))

theorem Prepared.transfer
    (h : Prepared cal P Tbar A ψ p₀) (h' : Prepared cal P' Tbar A ψ p₀)
    (r : Ready p₀ A R ψ cal.c (Inputs.size cal) K n)
    (sum : (n:ℝ)^b + (n:ℝ)^(2*ε) ≤ (n:ℝ)^p₀.nu) :
    Transfer cal P P' Tbar A ψ K b ε p₀ := by
  have eq := h.eq.trans h'.eq.symm
  have l := min_le_left P.t₁ P'.t₁
  have m := min_le_right P.t₁ P'.t₁
  have g := le_min h.pos.le h'.pos.le
  rw [← h.eq] at r
  refine ⟨h.actual.matching,h'.actual.matching,?_,?_⟩
  · intro e f u v x y
    have k := h'.classify f v
    have t := h'.small f (y.trans (by rw [h'.eq]; exact sum))
    rw [← eq] at k t
    exact r.unrelated l m g (h.classify e u) k
      (h.small e (x.trans (by rw [h.eq]; exact sum))) t
  · intro e f u a b
    have z : ¬marked B ψ f := by unfold marked at u ⊢; rw [← eq,← a,← b]; exact u
    have k := h'.classify f z
    have x := coincide (e:=e) (f:=f) eq a b
    have y := same_visits (B:=B) (ψ:=ψ) (e:=e) (f:=f) eq a b
    rw [← eq,← x,← y] at k
    refine r.shared l m g (h.classify e u) k (fun v w i j => ?_)
    exact (single (h.valid e) u i j).le.trans (by linarith [(cell_spec B.hT B.hL0).1])

theorem transfer_mix (profile : Calibration.Supply.{u} cal β)
    (fine : Fine p₀ ψ) (pp : ∀ ν ∈ Λ, 0 < ν) (member : p₀.nu ∈ Λ)
    (g : γ < ψ/2) (a : 0 < A) (bp : 0 < Tbar) (c : 0 ≤ C)
    (k : 0 ≤ K) (x : b < p₀.nu) (y : 2*ε < p₀.nu) :
    ∀ᶠ n : ℕ in atTop, ∀ {P P' : GroupSystem n},
      Prefix.{u} cal P β γ A C Tbar ψ Λ p₀ → Prefix.{u} cal P' β γ A C Tbar ψ Λ p₀ →
      Transfer cal P P' Tbar A ψ K b ε p₀ := by
  filter_upwards [prepare profile fine pp member g a bp c,
    tendsto_natCast_atTop_atTop.eventually (ready p₀ fine a (bulkTraceConst_pos B β) cal.cp
      (Inputs.size_one cal) k),
    tendsto_natCast_atTop_atTop.eventually (Repeat.power (max_lt x y) (show (0:ℝ) ≤ 2 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with n pre r z j
  have h : (1:ℝ) ≤ n := by exact_mod_cast j
  intro P P' H H'
  refine (pre H).transfer (pre H') r ?_
  rw [two_mul] at z
  exact (add_le_add (Real.rpow_le_rpow_of_exponent_le h (le_max_left ..))
    (Real.rpow_le_rpow_of_exponent_le h (le_max_right ..))).trans z

end Passages.Marks
end
end CoulombR12
