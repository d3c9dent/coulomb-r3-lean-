import CoulombR12.Returns.Conditions
import CoulombR12.Returns.TwoTime
import CoulombR12.Returns.Motion

/-! A prescribed integrable additional force, fixed before launch variables
are integrated. The flow preserves phase volume even with this force. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

open Density
structure Force (T : ℝ) where
  g : ℝ → R3
  int : IntegrableOn g (Icc 0 T)

namespace Force
instance : Zero (Force T) := ⟨⟨fun _ => 0,integrableOn_zero⟩⟩

def cost (H : Force T) := ∫ r in Icc 0 T, ‖H.g r‖
lemma cost_nn (H : Force T) : 0 ≤ H.cost := integral_nonneg fun _ => norm_nonneg _
@[simp] lemma cost_zero : (0 : Force T).cost = 0 := by simp [cost,show (0 : Force T).g = fun _ => 0 from rfl]

def go (H : Force T) (P : Density T) (s t : ℝ) (z : PhasePoint) :=
  if h : 0 ≤ T then (Window.canonical P).transport H.int (clip h s) z (clip h t) else z

variable (H : Force T) (P : Density T)

@[simp] lemma zero_go : (0 : Force T).go P = P.move := rfl

lemma go_eq (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    H.go P s t z = ((Window.canonical P).flow hs H.int).atPhase z t := by
  rw [go,dite_eq_left (hs.1.trans hs.2),clip_eq _ hs,clip_eq _ ht]
  rfl

theorem continuous_go {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {z : X → PhasePoint}
    (ha : Continuous a) (hb : Continuous b) (hz : Continuous z) :
    Continuous fun x => H.go P (a x) (b x) (z x) := by
  by_cases h : 0 ≤ T
  · let arg (x : X) : Icc 0 T × PhasePoint × Icc 0 T :=
      (clip h (a x),z x,clip h (b x))
    have c : Continuous arg :=
      ((clip_cont h).comp ha).prodMk (hz.prodMk ((clip_cont h).comp hb))
    let f (p : Icc 0 T × PhasePoint × Icc 0 T) :=
      (Window.canonical P).transport H.int p.1 p.2.1 p.2.2
    have hf : Continuous f := (Window.canonical P).continuous_transport H.int
    have he : (fun x => H.go P (a x) (b x) (z x)) = f ∘ arg := by
      funext x
      rw [go,dite_eq_left h]
      rfl
    rw [he]
    exact hf.comp c
  · simp only [go,dite_eq_right h]
    exact hz

theorem preserves (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    MeasurePreserving (H.go P s t) volume volume := by
  rw [show H.go P s t = fun z => ((Window.canonical P).flow hs H.int).atPhase z t
    from funext (H.go_eq P hs ht)]
  exact (Window.canonical P).flow_measurePreserving hs ht H.int (fun r _ => Local.canonical_sym P r)

theorem go_self (hs : s ∈ Icc 0 T) (z : PhasePoint) : H.go P s s z = z := by
  rw [H.go_eq P hs hs]
  exact ((Window.canonical P).flow hs H.int).initial hs z

theorem go_comp (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hu : u ∈ Icc 0 T) (z : PhasePoint) : H.go P t u (H.go P s t z) = H.go P s u z := by
  rw [H.go_eq P hs ht,H.go_eq P ht hu,H.go_eq P hs hu]
  exact (Window.canonical P).flow_restart hs ht hu H.int z

theorem dist_go (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z w : PhasePoint) :
    dist (H.go P s t z) (H.go P s t w) ≤ Real.exp (max 1 P.M * T) * dist z w := by
  have g := (Window.canonical P).flow_uniform_lip hs ht H.int
  rw [sub_zero] at g
  rw [H.go_eq P hs ht,H.go_eq P hs ht]
  exact g.dist_le_mul z w

theorem pos_step (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (z : PhasePoint) : (H.go P s u z).1 - (H.go P s t z).1 =
      ∫ r in t..u, (H.go P s r z).2 := by
  let B := Window.canonical P
  let w := H.go P s t z
  let U := B.flow ht H.int
  have i := ((B.phase_integrable H.int (U.continuousOn w)).mono_set
    (uIcc_subset_Icc ht hu)).intervalIntegrable
  have e := congrArg (ContinuousLinearMap.fst ℝ R3 R3) (U.equation w u hu)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ i,add_comm] at e
  have q : (U.atPhase w u).1 - w.1 = ∫ r in t..u, (U.atPhase w r).2 :=
    sub_eq_iff_eq_add.mpr e
  have id (x : ℝ) (hx : x ∈ Icc 0 T) : U.atPhase w x = H.go P s x z :=
    (H.go_eq P ht hx w).symm.trans (H.go_comp P hs ht hx z)
  rw [id u hu] at q
  exact q.trans (intervalIntegral.integral_congr fun r hr =>
    congrArg Prod.snd (id r (uIcc_subset_Icc ht hu hr)))

end Force

end Returns
end
end CoulombR12
