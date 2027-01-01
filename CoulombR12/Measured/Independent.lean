import CoulombR12.Measured.Coefficients

/-! From the paid impulse on the child and the cut comparison on the parent to both forecasts. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

open Successive (factor swing freeze)
open Cuts (exponent)
variable (v₀ : Uniform p F cal₀ A Λ M (Outer.constant cal₀ A M) d D Z (exponent A) k n)
    (limit : Cuts.Limit w cal₀ A C n)
    (h : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (sc : Budget w A n v q₁)
    (tag : Marks.marked F.base A.ψ (labels hn hc s(i₀,j₀)))
    (speed : q₁ ≤ (labels hn hc s(i₀,j₀)).initialScale)
    (ne : i₀ ≠ j₀)

include v₀ limit h sc tag speed ne in
lemma independent (time : s ∈ Icc 0 P.t₁) :
    ‖history P s i₀ - F.toDensity.move 0 s (history P 0 i₀)‖ ≤
      flight w F.base * cost A n v q₁ := by
  have a := Successive.flight (Restore.actual h)
    (Successive.paid_one v₀ h tag limit sc ne speed) (history P 0 i₀) time
  rw [sub_self,norm_zero,zero_add,mul_right_comm] at a
  rw [← Initial.reference F (show s ∈ Icc 0 σ from ⟨time.1,time.2.trans h.data.stop⟩)]
  exact a

include v₀ limit h sc tag speed ne in
lemma from_pin (comp : Comparison w F.base A P Q j₀ 8 (2*C₀) v q₁)
    (t : s ∈ Icc 0 P.t₁) (j : ∀ i, history P 0 i ∈ J₁)
    (pin : ‖z₁ - (history P s i₀ - history P s j₀)‖ ≤ 2*boxScaleP0 n v) :
    Echo F J₁ n A.ψ q₁ (tolerance w F cal₀ A M C₀ n v q₁) s (history Q 0 j₀) z₁ := by
  have a := ordered ne hn hc tag speed
  rw [h.physical.size] at a
  have b := comp.2.2 s t
  have u : s ∈ Icc 0 σ := ⟨t.1,t.2.trans h.data.stop⟩
  rw [show F.base.Φ s (history Q 0 j₀) = F.toDensity.move 0 s (history Q 0 j₀)
    from Initial.reference F u _] at b
  refine ⟨u,_,j i₀,_,j j₀,a.1,a.2,?_,?_⟩
  · apply approx u b (independent v₀ limit h sc tag speed ne t)
      (pin.trans (mul_le_mul_of_nonneg_left sc.start (by norm_num)))
    rw [← add_mul,← add_mul,← mul_assoc]
    exact toll sc (c:=inverse w F C₀) ((le_max_right ..).trans (le_max_right ..))
  rw [dist_comm,dist_eq_norm]
  exact comp.2.1.trans (toll sc ((le_max_left ..).trans (le_max_right ..)))

end
end CoulombR12.Measured
