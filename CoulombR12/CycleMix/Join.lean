import CoulombR12.CycleMix.Active

/-! Combine one or both active multipliers, allowing the two heavy-cycle sets to differ. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

open CoulombR3.Section2.Background
open Passages.Mixed (Control)

theorem add_pay {a b c : ℝ → ℝ} (h : ∀ t, a t ≤ b t+c t) (N : ℝ) (f g : ℝ → ℝ)
    (I : Set ℝ) (m : Measurable (I.indicator (fun x => ENNReal.ofReal (k N f g x))))
    (mb : Measurable b) (mi : MeasurableSet I) :
    pay N f g I a ≤ pay N f g I b + pay N f g I c := by
  unfold pay
  have z : AEMeasurable (fun x => ENNReal.ofReal (k N f g x) * ENNReal.ofReal (b x))
      (volume.restrict I) :=
    (m.aemeasurable.congr (ae_restrict_mem mi |>.mono (fun t ht => indicator_of_mem ht _))).mul
      mb.ennreal_ofReal.aemeasurable
  rw [← lintegral_add_left' z]
  exact lintegral_mono fun t => by
    rw [← mul_add]
    exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (h t)).trans (ENNReal.ofReal_add_le ..)) _

namespace History
variable (x : History D w b₀ Λ d M P) (y : History D w b₀ Λ d M P')
    (eq : p.initialScale = q.initialScale)
    (ap : Active B b₀ p)
include x y eq ap

lemma just (off : ¬Marks.marked B b₀.ψ q) :
    pay P.N (Repeat.radius p) (Repeat.radius q) (Icc 0 (min P.t₁ P'.t₁))
      (fun t => Real.sqrt (Lag.clip B b₀ p t)) ≤
      ENNReal.ofReal (10*cost P.N^2*Real.sqrt (Graph.total B b₀ p P.t₁ * Graph.total B b₀ q P'.t₁)) := by
  have b (t) : Real.sqrt (Lag.clip B b₀ p t) ≤ Lag.clip B b₀ p t :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans (Lag.clip_one ..),by nlinarith [Lag.clip_one B b₀ p t]⟩
  refine (bound x y eq ap off b (fun _ _ => le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  norm_num

theorem joint (aq : Active B b₀ q) :
    pay P.N (Repeat.radius p) (Repeat.radius q) (Icc 0 (min P.t₁ P'.t₁))
      (fun t => Real.sqrt (Lag.clip B b₀ p t * Lag.clip B b₀ q t)) ≤
      ENNReal.ofReal (10*cost P.N^2*Real.sqrt (Graph.total B b₀ p P.t₁ * Graph.total B b₀ q P'.t₁)) := by
  have u := bound x y eq ap aq.off (a':=Lag.clip B b₀ p) (fun _ => le_rfl)
    (fun h => (h aq.iso).elim)
  have v := bound y x eq.symm aq ap.off (a':=Lag.clip B b₀ q) (fun _ => le_rfl)
    (fun h => (h ap.iso).elim)
  rw [pay_swap,y.data.size.trans x.data.size.symm,min_comm,mul_comm (Graph.total B b₀ q P'.t₁)] at v
  have m : Measurable (Lag.clip B b₀ p) :=
    (Lag.multiplier B b₀ (fun _ => p)).measurable s(p.left,p.right)
  have b : Measurable ((Icc (0:ℝ) (min P.t₁ P'.t₁)).indicator
      (fun t => ENNReal.ofReal (k P.N (Repeat.radius p) (Repeat.radius q) t))) :=
    (minimum_cost P.hN (by norm_num : (0:ℝ) ≤ 2) (le_min x.data.date.le y.data.date.le)
      (regular p x.data.setup.h0 (min_le_left ..)) (regular q y.data.setup.h0 (min_le_right ..))).1
  refine (add_pay ?_ _ _ _ _ b m measurableSet_Icc).trans ((add_le_add u v).trans_eq ?_)
  · intro t
    have a₁ := Lag.clip_one B b₀ p t
    have b₁ := Lag.clip_one B b₀ q t
    exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end History

end
end CoulombR12.CycleMix
