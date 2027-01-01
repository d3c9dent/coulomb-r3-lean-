import CoulombR12.FullMark.Radius

/-! Both unforced forecasts from a displaced parent and an actual paired pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FullMark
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
open Measured (Frame Data Ready tolerance multiplier flight anchor)
open MarkPins (enlarged)
open Returns (Weights Threshold Buffered returnCondition)
open FirstEquality (power power_plus power_le)

variable (r₀ : Frame F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₁ y₁ P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₂ y₂ Q hn hc')
    (tag : tagged U q₀ j₁)
variable (ball : z₁ ∈ closedBall (history P 0 (α.father j₁)) (boxScaleP0 n v))

include r₀ a₁ tag ball

theorem witness {e : PhasePoint} (t : s ∈ Icc 0 P.t₁)
    (pin : ‖e - point (H:=H) P (α.child j₁) (α.father j₁) s‖ ≤
      tolerance w F cal₀ A M C₀ n v (L.speed j₁)) :
    Echo F J₁ n A.ψ (L.speed j₁) (tol w F cal₀ A M C₀ n v (L.speed j₁)) s z₁ e := by
  obtain ⟨_,_,_,h,_⟩ := a₁.real.pay
  have ma := (a₁.real.tags hn hc j₁).mp tag
  have sp := (a₁.shell j₁ tag).1.1
  rw [α.names j₁] at ma sp
  have sc := Data.scale r₀ a₁ tag
  have a := Measured.ordered (α.ne j₁) hn hc ma sp
  rw [h.physical.size] at a
  have f := Measured.independent r₀.regular r₀.limit h sc ma sp (α.ne j₁) t
  rw [Sym2.eq_swap] at ma sp
  have g := Measured.independent r₀.regular r₀.limit h sc ma sp (α.ne j₁).symm t
  have u : s ∈ Icc 0 σ := ⟨t.1,t.2.trans h.data.stop⟩
  have b := (mem_closedBall.mp ball).trans sc.start
  refine ⟨u,_,a₁.initial (α.child j₁),_,a₁.initial (α.father j₁),a.1,a.2,?_,
    b.trans (lo sc cal₀ M C₀)⟩
  have m : ‖history P s (α.father j₁) - F.toDensity.move 0 s z₁‖ ≤
      (flight w F.base + growth F.toDensity) * cost A n v (L.speed j₁) := by
    rw [add_mul,←dist_eq_norm]
    rw [←dist_eq_norm] at g
    rw [dist_comm] at b
    exact (dist_triangle _ _ _).trans (add_le_add g (((F.toDensity.move_lipschitz F.origin u).dist_le_mul
      _ _).trans (mul_le_mul_of_nonneg_left b (growth_pos F.toDensity).le)))
  apply approx u m f pin
  unfold tolerance tol
  rw [←add_mul,←add_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) sc.positive.le

theorem paired_test (pair : paired q₀ j₁) :
    DatedPin.Block F J₁ (tol w F cal₀ A M C₀ n v (L.speed j₁)) (L.speed j₁)
      (Measured.size w cal₀) (anchor α i v₁ t₀ U Y₀ j₁) z₁ (y₁.1 j₁) := by
  have sc := Data.scale r₀ a₁ tag
  have h := witness r₀ a₁ tag ball (Data.anchor_in a₁ j₁) (e:=y₁.1 j₁)
    (by rw [Data.measured a₁ pair,sub_self,norm_zero]
        exact sc.positive.le.trans (Measured.basic sc cal₀ M C₀))
  have u := a₁.real.block_bound r₀.bounds a₁.shell a₁.rel j₁ pair
  refine ⟨⟨_,a₁.initial (α.father j₁),(mem_closedBall.mp ball).trans
    (sc.start.trans (lo sc cal₀ M C₀))⟩,?_,?_⟩
  · rw [Prod.norm_def,Measured.size_eq]
    exact (max_le u.1 u.2).trans (le_add_of_nonneg_right (by positivity [sc.pos]))
  intro big
  exact (h.alternative (zero_lt_one.trans_le sc.large) sc.pos
    ((Measured.room sc cal₀ M C₀).trans (smaller sc cal₀ M C₀))).resolve_left
      (fun l => big.not_ge (slow sc cal₀ M C₀ l))

end
end CoulombR12.FullMark
