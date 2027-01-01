import CoulombR12.Measured.Ready

/-! Freeze a single completion for a whole section. Its conditional cover costs at most N to the minus ud. -/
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

variable (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₁ y₁ P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₂ y₂ Q hn hc')
    (tag : tagged U q₀ j₁)

variable (pr : Proper q₀.order) (move : Moved q₀ U v₁ v₂)
    (comp : Comparison w F.base A P Q (α.father j₁) 8 (2*C₀) v (L.speed j₁))

def cover (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ v : ℝ) (J₁ : Set PhasePoint) (i : ℕ)
    (α : Orientation q₀) (t₀ : H.verts → ℝ) (U : Set (Sym2 (Fin n)))
    (Y₀ : Set (Sym2 H.verts)) (L : Volume.Shell q₀)
    (v₂ : Times q₀) (Q : GroupSystem n) (j : Ed q₀) : Set RoughPin :=
  let p := tolerance w F cal A M C₀ n v (L.speed j)
  let z := history Q 0 (α.father j)
  if paired q₀ j then
    univ ×ˢ MarkPins.block F J₁ p (size w cal*L.speed j) (anchor α i v₂ t₀ U Y₀ j) z
  else splitLaw F A J₁ n p (size w cal) M (L.speed j) z

include r₀ a₁ a₂ tag pr move comp in
lemma member : (v₁ j₁,y₁.1 j₁) ∈ cover F w cal₀ A M C₀ v J₁ i α t₀ U Y₀ L v₂ Q j₁ := by
  simp only [cover]
  split
  next p => exact ⟨trivial,paired_mem r₀.toFrame a₁ a₂ tag comp pr move p⟩
  next o =>
    unfold splitLaw
    split
    · exact ⟨(Data.time a₁ tag o).1,Data.velocity r₀.toFrame a₁ tag o⟩
    next g =>
      exact separate_mem r₀.toFrame a₁ tag o comp
        (r₀.fit _ (Data.bounds a₁ tag).2 (lt_of_not_ge g))

include r₀ a₂ tag in
lemma price :
    Volume.laws w cal₀ A v L U j₁ (cover F w cal₀ A M C₀ v J₁ i α t₀ U Y₀ L v₂ Q j₁)
      ≤ saving n := by
  have sc := Data.scale r₀.toFrame a₂ tag
  have h := r₀.safe _ (a₂.initial (α.father j₁))
  have np := zero_lt_one.trans_le sc.large
  have ok := r₀.fit _ sc.top
  simp only [cover]
  split
  next p =>
    have a := Data.anchor_in a₂ j₁
    have u : anchor α i v₂ t₀ U Y₀ j₁ ∈ Icc 0 σ := ⟨a.1,a.2.trans a₂.real.ends⟩
    have b := phase w cal₀ A M C₀ v sc.large sc.pos h u ok
    exact (packed w cal₀ A v L U j₁ p _).trans
      ((mul_le_mul_right b _).trans (multiply np sc.pos r₀.first))
  next o =>
    have y := r₀.fees.control q₀ ((Volume.top_pos w).le.trans r₀.lo) r₀.hi j₁
    have z := split_bound (A:=A) y (Volume.extent_pos w F.base) h sc.large sc.pos sc.top
      (zero_le_one.trans r₀.M₁) (zero_lt_one.trans_le (size_lo w cal₀))
      (sc.positive.trans_le (basic sc cal₀ M C₀)) ok
    rw [Volume.price_eq _ _ _ _ _ _ _ o,ite_eq_left tag,smul_apply,smul_eq_mul]
    exact (mul_le_mul_right z _).trans (r₀.second _ (Data.height r₀.toFrame a₂ tag o).2)

end
end CoulombR12.Measured
