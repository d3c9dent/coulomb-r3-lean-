import CoulombR12.Marks.Endpoint

/-! Physical hypotheses for the mixed-moment theorem. Each prefix carries
its own physical sample, data, graph estimates, and tests. -/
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

structure Prefix (cal : Calibration B) (P : GroupSystem n)
    (β γ A C Tbar ψ : ℝ) (Λ : Finset ℝ) (p : LocalTestParams) : Prop where
  data : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (S : CharacteristicSample B n Ω)
    (w : Ω) (s : ℝ), Data B S w s P β γ A C Tbar
  ordinary : ∀ e : LocalEdge P, Marks.ordinary ψ e
  tests : Before B P Tbar A ψ cal.tol Λ
  physical : NoStrictPhysicalLocalTests P p B.T Tbar A
  tree : ∀ e f : LocalEdge P, e.Adj f →
    weight e B.T Tbar A * weight f B.T Tbar A ≤ P.N ^ (1+p.deltaStar)

structure Prepared (cal : Calibration B) (P : GroupSystem n)
    (Tbar A ψ : ℝ) (p : LocalTestParams) : Prop where
  eq : P.N = n
  pos : 0 < P.t₁
  valid : ∀ e : LocalEdge P, ordinary ψ e
  actual : Angles.Local B P cal.tol Tbar A p
  classify : ∀ e : LocalEdge P, ¬marked B ψ e →
    Classified p P.N P.t₁ cal.c (Inputs.size cal) ψ e.initialScale (cell B.T B.L0)
      (Repeat.radius e) (touch B ψ e) (Inputs.flagged e cal p)
  small : ∀ e : LocalEdge P, weight e B.T Tbar A ≤ P.N ^ p.nu →
    Light p P.N P.t₁ (Repeat.radius e)

theorem prepare (calibration : Calibration.Supply.{u} cal β)
    (fine : Fine p₀ ψ) (pp : ∀ ν ∈ Λ, 0 < ν) (member : p₀.nu ∈ Λ)
    (g : γ < ψ/2) (a : 0 < A) (b : 0 < Tbar) (c : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n}, Prefix.{u} cal P β γ A C Tbar ψ Λ p₀ →
      Prepared cal P Tbar A ψ p₀ := by
  have v := bulkTraceConst_pos B β
  filter_upwards [Calibration.local_result calibration p₀
    (by linarith [fine.tiny] : γ < 1/6) a b c,
    supply (β:=β) cal fine.pos g c a,
    tendsto_natCast_atTop_atTop.eventually (jump_list cal fine.pos pp),
    tendsto_natCast_atTop_atTop.eventually (powers p₀ fine a v (Inputs.size_one cal))]
    with n base su ju sc
  intro P h
  obtain ⟨Ω,i,S,w,s,H⟩ := h.data
  have eq := H.physical.2.2.2.2.1
  rw [← eq] at su ju sc
  have app := calibration H.physical H.bulk.2.1
  have ang := base H.physical H.bulk h.physical h.tree
    (fun e he => h.tests.cap H ju su (h.ordinary e) he (app e he) member fine.fine)
  refine ⟨eq,h.tests.pos,h.ordinary,ang,?_,?_⟩
  · intro e off
    have t := H.trace su.base.nat e
    exact Inputs.classified e sc h.tests.h0 H.ht b a v H.bu t.2 t.1 ang (app e)
      (fun iso => h.tests.facts H ju su (h.ordinary e) off iso (app e iso))
  · intro e x
    exact Inputs.light_case e sc h.tests.h0 H.ht b a v (H.trace su.base.nat e).2 x
end Passages.Marks
end
end CoulombR12
