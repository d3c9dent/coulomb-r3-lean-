import CoulombR12.Fan.Packing

/-! Three nested compact sets for the launch test. Their gap and density bounds hold simultaneously for all n. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


variable {P : GroupSystem n} {D₀ : ℝ}
open CoulombR12.Exceptional.Application

open Passages CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x₀ : Free n} {W₀ : Monitor.Targets}
    {Z₀' : ℝ} {Λ : Finset ℝ} {u₀ : Graph.Settings} {r₁ : Coordinates.Range}

open Sync
variable {e₀ : LocalEdge P}

open CoulombR3.Section3.Stop (Decay)
variable {w₁ : Weights} {S : Threshold w₁ (Initial.law F.extended)}
    {w₀ : ℕ → Monitor.Targets} {J₀ : ℕ → Set PhasePoint}

def shell (F : FlowData a T) (S : Threshold w₁ (Initial.law F.extended)) (c : ℝ) (j n : ℕ) :=
  S.layer (F.extended.f 0) n c j

structure Layers (F : FlowData a T) (S : Threshold w₁ (Initial.law F.extended)) (c : ℝ) : Prop where
  cp : 0 < c
  valid : ∀ n j : ℕ, j ≤ 3 → ∀ z ∈ shell F S c j n,
    S.s n/2 ≤ w₁.θ z ∧ S.s n/2 ≤ w₁.Γ z

theorem layers (F : FlowData a T) (S : Threshold w₁ (Initial.law F.extended)) :
    ∃ c, Layers F S c := by
  obtain ⟨c,p,h⟩ := S.layers (Initial.initial_compact F) 3
  exact ⟨c,p,h⟩

namespace Layers
variable (g : Layers F S c)
include g

lemma buf (n : ℕ) : Buffered S c n (Initial.inner F S n) := by
  intro z h
  rw [←Initial.outer_eq] at h
  exact (g.valid n 1 (by decide) z h).2

lemma inside {i j : ℕ} (p : i ≤ j) :
    shell F S c i n ⊆ shell F S c j n := by
  rintro z ⟨x,e,h⟩
  exact ⟨x,e,h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p) (mul_pos g.cp (S.pos n)).le)⟩

lemma base (j n : ℕ) : Initial.inner F S n ⊆ shell F S c j n := by
  simpa only [shell,Threshold.start_layer,Initial.inner] using g.inside (n:=n) (Nat.zero_le j)

lemma range (n : ℕ) (j : ℕ) (p : j ≤ 3) :
    LaunchTest.Range (shell F S c j n) (F.c₀ + 3*c) := by
  refine ⟨(S.compact_layer (Initial.initial_compact F) n c j).isClosed,by linarith [F.hc₀,g.cp],?_⟩
  intro z a
  obtain ⟨w,e,t⟩ := g.inside p a
  rw [← dist_zero_right,add_comm]
  norm_num only [Nat.cast_ofNat] at t
  exact (dist_triangle z w 0).trans (add_le_add (t.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right g.cp.le (S.bound n)) (by norm_num))) (Initial.inner_bound F S n e))

lemma fit :
    ∀ᶠ n in atTop, LaunchTest.buffer (Initial.inner F S n) (shell F S c 2 n) (LaunchTest.fine n) := by
  filter_upwards [Initial.probe_fits F S g.cp] with n p z e w h
  refine g.inside (show 1 ≤ 2 by decide) (p z e w (h.trans ?_))
  unfold Initial.probe
  have : 0 ≤ LaunchTest.fine n := by unfold LaunchTest.fine; positivity
  linarith

lemma gap {r : ℝ} (p : 0 < r) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, LaunchTest.buffer (shell F S c j n)
      (shell F S c (j+1) n) (A*(n:ℝ)^(-r)) := by
  filter_upwards [S.beats zero_le_one p (A/c)] with n h j
  rw [Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ g.cp,mul_comm (S.s n)] at h
  exact fun _ z _ e => S.next_layer z (e.trans h)

end Layers

end
end CoulombR12.Fan
