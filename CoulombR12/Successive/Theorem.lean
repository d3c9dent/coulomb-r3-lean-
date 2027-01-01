import CoulombR12.Successive.Projection

/-! The successive-cut bound on genuine projections, uniformly over the dyadic mark shells. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Successive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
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

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₂ t₀ U Y₀ Q)
variable (pr : Proper q₀.order)
open Cuts (exponent)
def Verified (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z C₀ : ℝ) (k b n : ℕ) :=
  ∀ {P Q : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {H : Full n} {i : ℕ} {q : Branch H} {m : Coordinates.Range.Mode H} {o : Bool}
    {v₁ v₂ : Times q} {t₀ : H.verts → ℝ} {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)}
    {root parent child : H.verts} {v : ℝ} {α : Orientation q} {use : Set (Ed q)}
    {tags weak : Set (Sym2 H.verts)} {y₁ y₂ : Phases (Ed q) × PhasePoint}
    {L : Volume.Shell q} {j : Ed q},
    Proper q.order → Scales.maximum w ≤ v →
    Realizes F w cal A Λ β d M ε D Z k b i q m o v₁ t₀ U Y₀ P →
    Realizes F w cal A Λ β d M ε D Z k b i q m o v₂ t₀ U Y₀ Q →
    Fits α use v₁ (scene q i v₁ t₀ U Y₀) →
    Related α root use v₁ (scene q i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁ →
    Related α root use v₂ (scene q i v₂ t₀ U Y₀) (boxScaleP0 n v) Q y₂ →
    Projection q U root parent child tags weak v₁ v₂ y₁ y₂ v C₀ →
    Changed F.base A H hn hc weak → Changed F.base A H hn hc' weak →
    Volume.OnShell L U hn hc → Volume.OnShell L U hn hc' →
    j.val = s(parent,child) →
    Comparison w F.base A P Q parent 8 (2*C₀) v (L.speed j)
theorem verified
    (u : Uniform p F cal₀ A Λ M (Outer.constant cal₀ A M) d D Z (exponent A) k n)
    (sm : Small w cal₀ M D Z k (buffer w b) n)
    (l : Cuts.Limit w cal₀ A (Restore.finalCost w F.base Z k (buffer w b) 8 (2*C₀)) n)
    (hm : 1 ≤ M) (cp : 0 ≤ C₀) :
    Verified F w cal₀ A Λ β d M ε D Z C₀ k b n := by
  intro P Q hn hc hc' H i q m o v₁ v₂ t₀ U Y₀ root parent child v α use tags weak y₁ y₂ L j
    pr vp r₁ r₂ fit a₁ a₂ sec ch ch' sh sh' eq
  obtain ⟨_,_,_,h,f⟩ := r₁.pay
  obtain ⟨_,_,_,h',g⟩ := r₂.pay
  have cut := project r₁ r₂ pr a₁ a₂ sec u.reg.bar fit (h.twin h') ch ch'
  have tag : tagged U q j := by
    rw [tagged,label,eq]
    exact (sec.marked _ sec.current).1
  have e := (r₁.tags hn hc j).mp tag
  have e' := (r₂.tags hn hc' j).mp tag
  have s := (sh j tag).1.1
  have s' := (sh' j tag).1.1
  have sc : Budget w A n v (L.speed j) := ⟨vp,l.n₁,L.pos j,s.trans (min_le_left ..)⟩
  rw [eq] at e e' s s'
  exact compare u h h' f g cut l sc e e' s s' hm sm (by norm_num) (by positivity)

/-- R12 cut:cut. Uniform on all sections of the decoded tree, including sections
with earlier marked times removed and an absolute measurement of radius C₀ P₀. -/
theorem lemma_cut (F : FlowData a σ) (cal : Calibration F.base)
    (p : Scales.Tiny w ε) (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ {Λ : Finset ℝ} {d M : ℝ}, Dates.Slots w Λ d → 1 ≤ M →
    ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n →
    ∀ β : ℝ, Verified F w cal A Λ β d M ε D Z C₀ k b n := by
  filter_upwards [Restore.uniform F cal p delta] with Z z D dp k b A h Λ d M sl hm C₀ cp
  have e : Scales.maximum w ≤ exponent A := (Scales.first_upper w 0 0).trans
    (by unfold exponent; linarith only [h.fine,A.pp])
  have g : w.γ < exponent A := by unfold exponent; linarith only [h.gamma,A.pp]
  filter_upwards [z D dp k (buffer w b) A h sl hm e g,tendsto_natCast_atTop_atTop.eventually
    (Cuts.limit w cal A (Restore.finalCost w F.base Z k (buffer w b) 8 (2*C₀)))]
      with n u fee term β
  exact verified (u term).1 (u term).2 fee hm cp

end
end CoulombR12.Successive
