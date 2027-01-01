import CoulombR12.Measured.Read

/-! Identify the integrated event at the actual separate mark, for every representative. -/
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

variable (r₀ : Frame F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₁ y₁ P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₂ y₂ Q hn hc')
    (tag : tagged U q₀ j₁)

open MarkPins (reserve widen)
structure Fast (F : FlowData a σ) (A : Graph.Settings) (n : ℕ) (q₁ P₁ : ℝ) : Prop where
  high : Marks.cutoff n A.ψ < q₁
  small : P₁ ≤ cutoffV F q₁
  gap : widen F P₁ < q₁
  room : reserve F P₁ ≤ Initial.probe n

def window (M N Q : ℝ) := M*radius N Q / Q

def separate (F : FlowData a σ) (J₁ : Set PhasePoint) (P₁ R M N Q : ℝ) (z : PhasePoint) :=
  {y ∈ MarkPins.central F J₁ P₁ R (window M N Q) z | 0 ≤ y.1 → cutoffV F Q < ‖y.2.2‖}

variable (out : ¬paired q₀ j₁)
    (comp : Comparison w F.base A P Q (α.father j₁) 8 (2*C₀) v (L.speed j₁))

include r₀ a₁ tag comp out in
lemma separate_mem
    (fast : Fast F A n (L.speed j₁) (tolerance w F cal₀ A M C₀ n v (L.speed j₁))) :
    (v₁ j₁,y₁.1 j₁) ∈ separate F J₁ (tolerance w F cal₀ A M C₀ n v (L.speed j₁))
      (size w cal₀ * L.speed j₁) M n (L.speed j₁) (history Q 0 (α.father j₁)) := by
  have a := Data.impact r₀ a₁ tag out
  rcases lt_or_ge (v₁ j₁) 0 with b|b
  · exact ⟨Or.inl ⟨⟨a.1,b.le⟩,Data.velocity r₀ a₁ tag out⟩,fun h => (b.not_ge h).elim⟩
  have t := (Data.time a₁ tag out).2
  have m := a.2
  rw [show pin (v₁ j₁) = v₁ j₁ from max_eq_left b] at t m
  have sc := Data.scale r₀ a₁ tag
  have e := Data.positive a₁ out b
  have p := Data.echo r₀ a₁ tag t comp e
  have g : ‖(y₁.1 j₁).1‖ ≤ tolerance w F cal₀ A M C₀ n v (L.speed j₁) := by
    rw [Prod.norm_def] at e
    have h := (le_max_left ..).trans e
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add h m).trans ?_)
    rw [add_comm]
    exact central sc cal₀ M C₀ (zero_le_one.trans r₀.M₁)
  have q := MarkPins.to_separate p (zero_lt_one.trans_le sc.large) sc.pos (room sc cal₀ M C₀)
    g fast.high fast.small
  have f := (norm_nonneg _).trans g
  have y : (1:ℝ) ≤ 2*(1+2*growth F.toDensity) := by linarith [growth_pos F.toDensity]
  exact ⟨Or.inr ⟨p.time,g.trans (by rw [widen,←mul_assoc]; exact le_mul_of_one_le_left f y),q.1⟩,
    fun _ => q.2⟩

end
end CoulombR12.Measured
