import CoulombR12.Route.Flow
import CoulombR12.Fork.Parents

/-! Restrict a signed ATG characteristic to physical times by uniqueness. Its initial velocity and impulse give the variation bound needed in the free-branch integral. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}

namespace Frame
variable (d : Frame V a T)

open Returns
attribute [local irreducible] Density.move Force.go
variable {P : Density T}


theorem restrict_flow {g : ℝ → R3} (j : IntegrableOn g (Icc (-a) T))
    (k : IntegrableOn g (Icc 0 T)) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (Z : PhasePoint) :
    (d.B.flow (show s ∈ Icc (-a) T from ⟨d.reg.origin.1.trans hs.1,hs.2⟩) j).atPhase Z t =
      (d.B.flow hs k).atPhase Z t := by
  have sub : Icc 0 T ⊆ Icc (-a) T := Icc_subset_Icc d.reg.origin.1 le_rfl
  let U := d.B.flow (sub hs) j
  let L : RoughIntegralFlow 0 T s (d.B.phase g) :=
    ⟨U.atPhase,fun z => (U.continuousOn z).mono sub,fun z t h => U.equation z t (sub h)⟩
  have h := L.restart (d.B.flow hs k) hs hs
    (zero_le_one.trans (le_max_left (1:ℝ) d.B.lip))
    (fun _ c => d.B.phase_integrable k c) (fun t _ => d.B.phase_lipschitz g t) Z ht
  rw [L.initial hs] at h
  exact h.symm

def impulse (x : V) : Force T :=
  ⟨d.g.force x,(d.g.integrable x).mono_set (Icc_subset_Icc d.reg.origin.1 le_rfl)⟩

def path (P : Density T) (p : V → RoughPin) (x : V) (t : ℝ) :=
  (d.impulse x).go P 0 t (d.initial p x)

theorem path_eq (h : d.B = Window.canonical P) (p : V → RoughPin)
    (x : V) (ht : t ∈ Icc 0 T) : d.path P p x t = d.run p x t := by
  have h₀ := left_mem_Icc.mpr (ht.1.trans ht.2)
  rw [path,Force.go_eq _ _ h₀ ht,←h]
  exact (d.restrict_flow (d.g.integrable x) (d.impulse x).int h₀ ht (d.initial p x)).symm

theorem parent (h : d.B = Window.canonical P) (b : d.Bound p x D)
    (m : P.M*T+(d.impulse x).cost ≤ D) : Fork.Parent T D (d.path P p x) := by
  refine Fork.parent_of_forced P (d.impulse x) (left_mem_Icc.mpr d.reg.origin.2)
    (d.initial p x) m ?_
  intro t ht
  change ‖(d.path P p x t).2‖ ≤ D
  rw [d.path_eq h p x ht]
  exact b t ⟨d.reg.origin.1.trans ht.1,ht.2⟩

end Frame

end
end CoulombR12.Route
