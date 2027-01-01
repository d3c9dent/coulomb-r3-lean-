import CoulombR12.RepeatHit.Size

/-! Replacing a negative observation by zero keeps the lag for every late launch. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatHit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Primitive (full price Signal Accurate)
open Unforced (grain)
open TreeVolume (Ed)
open TreeVolume.Kick (shear_gap cast_sub)
open PinMoment (pin)
open Restoration (castPin segment)
open Seeds (internal)
variable {H : Full n} {a₀ : Specification.Route w H}
    {p₀ : PhasePoint} {g : ℝ → R3} {l : ℕ} {U : Set (GroupSystem n)}
open CommonPath (Tracks Fits step factor limit)
open Comparison (error)
open TreeVolume (here)
variable {X₁ X₂ : ℝ → PhasePoint} {b₀ : RoughPin} {o : Fin n}
    {c : ℝ} {γ : H.verts} {R : ℝ}

def Later (B : GroupSystem n) (i j : Fin n) (s : ℝ) :=
  ∃ t ∈ Icc 0 B.t₁, VelocityTest.lag n ≤ |t-s| ∧ dist (B.x j t) (B.x i t) ≤ here n

include tr in
lemma later (out : Repeated.Outbound F A B) (hs : s ∈ Icc (-A.Tbar) T)
    (h : VelocityTest.lag n ≤ s) (nm : VelocityTest.name e = s(i,j))
    (hit : B.N^(-(1/1000:ℝ)) ≤ Rt e T A.Tbar A.A B.t₁) : Later B i j s := by
  obtain ⟨t,l,f,q⟩ := Repeated.second_time tr out hs hit
  have hw : pin t ∈ Icc 0 B.t₁ := ⟨le_max_right ..,max_le l.2 tr.pos.le⟩
  unfold Pins.scaleAt at q
  rw [min_eq_left (show max t 0 ≤ B.t₁ from hw.2)] at q
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have b : dist (B.x e.left (pin t)) (B.x e.right (pin t)) ≤ here n := by
    rw [dist_eq_norm]
    exact TreeVolume.small_dist B _ _ _ nn q
  refine ⟨pin t,hw,?_,?_⟩
  · rcases le_total t 0 with y|y
    · rw [pin,max_eq_right y,zero_sub,abs_neg]
      exact h.trans (le_abs_self _)
    rw [pin,max_eq_left y];exact f.le
  rcases Sym2.eq_iff.mp nm with r|r
  · rw [←r.1,←r.2,dist_comm]
    exact b
  rw [←r.1,←r.2]
  exact b

def Shot (B : GroupSystem n) (i j o : Fin n) (q : RoughPin) :=
  q.1 ∈ Icc 0 B.t₁ ∧ dist (B.x j q.1) (B.x o q.1) ≤ here n ∧
    dist q.2.2 (B.v j q.1-B.v o q.1) ≤ 2*grain n ∧ Later B i j q.1

open Probe

lemma reset {z : R3}
    (d : dist (X₁ s) (history B s o) ≤ r*grain n)
    (x : dist (B.x j s) (B.x o s) ≤ here n)
    (v : dist z (B.v j s - B.v o s) ≤ 2*grain n)
    (nn : 1 ≤ (n:ℝ)) :
    dist (Probe.origin X₁ 0 s z) (history B s j) ≤ (r+4)*grain n := by
  have h : dist ((0,z) : PhasePoint) (history B s j - history B s o) ≤ 2*grain n := by
    rw [Prod.dist_eq]
    refine max_le ?_ v
    rw [dist_zero_left,Prod.fst_sub,←dist_eq_norm]
    exact (x.trans (small_here nn)).trans (by linarith [Unforced.grain_pos (zero_lt_one.trans_le nn)])
  have a := dist_add_add_le (X₁ s) (0,z) (history B s o) (history B s j-history B s o)
  rw [add_sub_cancel] at a
  have q : Probe.origin X₁ 0 s z = X₁ s + (0,z) := by simp [Probe.origin,Fork.base]
  rw [q,add_mul]
  exact a.trans (add_le_add d (h.trans (by linarith [Unforced.grain_pos (zero_lt_one.trans_le nn)])))

end
end CoulombR12.RepeatHit
