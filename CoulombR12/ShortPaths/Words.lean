import CoulombR12.ShortPaths.Measurable
import CoulombR12.ShortPaths.One

/-! Paths with a light edge cost one square-root saving, after deleting the correct end and summing the choice of light edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open PathProduct

def edge (B : IntervalBackground) (X Y : ℝ → PhasePoint) (z : PathProduct.Sample k) :=
  fanWordPhase B.toVlasovBackground X Y z

def someLight (B : IntervalBackground) (s b R : ℝ) (X Y : ℝ → PhasePoint) (Q : ι → ℝ) (k : ℕ) :=
  {z : PathProduct.Sample k | (∀ j : Fin (k+1), met s b R (edge B X Y z j.castSucc) (edge B X Y z j.succ)) ∧
    ∃ j : Fin (k+1), light B s b R Q (edge B X Y z j.castSucc) (edge B X Y z j.succ)}

def shortCost (B : IntervalBackground) (R : ℝ) (k : ℕ) :=
  (k+1:ℝ) * (first B R * unit B R ^ (k-1))

theorem first_case [Fintype ι] (hs : s ∈ Icc 0 B.T) (hb : 0 < b) (hb1 : b ≤ 1)
    (hR : B.C0 + B.Emax ≤ R) (x : Track s b R X) (y : Track s b R Y)
    (g : Grid b Q) (hk : 1 ≤ k) :
    (law B k).real (someLight B s b R X Y Q k) ≤ shortCost B R k * b^(2*k)*Real.sqrt b := by
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  obtain ⟨u,f⟩ := costs B rn
  have l (Z : ℝ → PhasePoint) (e : Z = X ∨ Z = Y) :
      Family s (fun _ : PhasePoint × PhasePoint => Z) := by
    rcases e with rfl|rfl
    · exact ⟨x.meas.comp measurable_snd,fun _ => x.cont⟩
    · exact ⟨y.meas.comp measurable_snd,fun _ => y.cont⟩
  have a : Family s (fun z : PhasePoint × PhasePoint => free B z.1) :=
    ⟨B.hΦ_joint.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)),
      fun _ => free_cont hs.2 _⟩
  have d : Family s (fun z : PhasePoint × PhasePoint => free B z.2) :=
    ⟨B.hΦ_joint.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)),
      fun _ => free_cont hs.2 _⟩
  have q := fanWord_short_class B.toVlasovBackground hk X Y (light B s b R Q) (met s b R)
    (by positivity : 0 ≤ first B R*b^2*Real.sqrt b) (by positivity : 0 ≤ unit B R*b^2)
    (fun _ _ h => reverse h) (fun _ _ h => swap h)
    (fun Z e => (both (Q:=Q) (l Z e) d hs.1).2)
    (fun Z e => (both (B:=B) (Q:=Q) (l Z e) d hs.1).1)
    (both (Q:=Q) a d hs.1).2 (both (B:=B) (Q:=Q) a d hs.1).1
    (fun Z e => (one hs hb hb1 hR x y (Z:=Z) e g).2)
    (fun Z e => (one hs hb hb1 hR x y (Z:=Z) e g).1)
  refine q.trans_eq ?_
  unfold shortCost
  rw [mul_pow,←pow_mul,show 2*k = 2+2*(k-1) by omega, pow_add]
  ring

end
end CoulombR12.ShortPaths
