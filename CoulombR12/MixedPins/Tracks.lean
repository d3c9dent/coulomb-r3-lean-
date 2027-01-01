import CoulombR12.MixedPins.Valid

/-! Variation on every rough trajectory follows from the selected clock path, with two time units for each paired edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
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
open Measured (Ready Live saving)
open Successive (rank Exterior list low)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

variable (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (pr : Proper q₀.order)
    {s₀ S : Finset (Ed q₀)} {Y₁ : Set (Ed q₀ → RoughPin)} {p₀ : Ed q₀ → RoughPin}
    {f : (Ed q₀ → RoughPin) → ℝ≥0∞} {c₁ : ℝ≥0∞}
    {wt : Ed q₀ → (Ed q₀ → RoughPin) → ℝ≥0∞}
    (home : q₀.order.z root = root) (away : Away α root)
    (vis : ∀ g ∈ Y₁, Live F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L S g z₁)
    (scope : Exterior (list q₀ U S) (low q₀ U S) m)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ} {U₁ : B₁.Pulses C n}
    {g₁ g₂ : Ed q₀ → RoughPin}
open Measured (times points anchor Data)

variable (loc : Placed B₁ q₀ root)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g₁) (points g₁ z₁) P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g₂) (points g₂ z₂) Q hn hc')

open Primitive (route)
open Restoration (linkAt no_repeat count_trail change_cost)
open Reduction (edges)

def pathTime (w : Coordinates.Range) (T Z : ℝ) (k b : ℕ) :=
  w.variation Z k (buffer w b)*T + 2*w.g

include loc away a₁ in
lemma tick {x y : H.verts} (e : B₁.edge x y) :
    let h₀ := pin (array α i t₀ U Y₀ g₁ y).1
    let h₁ := pin (putTimes q₀ (times g₁) s(x.val,y.val))
    |h₀-h₁| ≤ 1 ∧ (¬q₀.order.R.Adj x y → h₀ = h₁) := by
  obtain ⟨j,rfl,rfl⟩ := loc.all away e
  have eq : s((α.father j).val,(α.child j).val) = label q₀ j := by
    rw [label,α.names,Sym2.eq_swap]; rfl
  dsimp only
  rw [entry (loc.inj away),eq,put_eq]
  unfold value
  split
  next z =>
    have e := a₁.anchor_in j
    have l := (latest a₁ j).trans (a₁.real.ends.trans F.base.hT_le_one)
    have mn := e.2.trans (a₁.real.ends.trans F.base.hT_le_one)
    refine ⟨?_,fun h => (h ?_).elim⟩
    · simp only [pin,times,max_eq_left e.1,abs_sub_le_iff]
      constructor
      · exact (sub_le_self _ (le_max_right ..)).trans mn
      exact (sub_le_self _ e.1).trans (max_le l zero_le_one)
    unfold paired at z
    rw [α.names] at z
    exact (show q₀.order.R.Adj _ _ from z).symm
  exact ⟨by simp [times],fun _ => rfl⟩

include a₁ loc away in
theorem tracks (dp : 0 < D) :
    Primitive.Tracks B₁ (array α i t₀ U Y₀ g₁) (pathTime w σ Z k b) (100*D*Real.log n) := by
  obtain ⟨_,_,_,s,r⟩ := a₁.real.pay
  have cnt : (edges q₀.order.R).card ≤ w.g := by
    rw [r.gen.pairs]
    exact Insertion.pair_count s.chosen i
  intro y
  let W := route B₁ y
  let f := W.getVert
  let t := fun j => pin (putTimes q₀ (times g₁) s((f j).val,(f (j+1)).val))
  let g := Primitive.clock B₁ (array α i t₀ U Y₀ g₁) y
  have p : InjOn f (Iic W.length) := (treePath_isPath ..).getVert_injOn
  have adj (j) (h : j < W.length) : H.Adj (f j) (f (j+1)) := by
    apply a₁.real.span.2.1
    rw [←loc.graph]
    exact W.adj_getVert_succ h
  constructor
  · have size : W.length ≤ (edges H.coe).card := by
      rw [← Finset.card_range W.length]
      exact Finset.card_le_card_of_injOn (linkAt f)
        (fun j hj => edges_iff.mpr (adj j (Finset.mem_range.mp hj))) (no_repeat p)
    exact (Nat.cast_le.mpr size).trans (Insertion.graph_size dp s.chosen)
  have vary : pathVar W.length t ≤ w.variation Z k (buffer w b)*σ :=
    r.tracks _ (fun j => (f j).val) (fun _ hi _ hj e => p hi hj (Subtype.ext e)) adj
  have d (j) (hj : j < W.length) : |g j - t j| ≤ 1 ∧
      (¬q₀.order.R.Adj (f j) (f (j+1)) → g j = t j) :=
    tick away loc a₁ (Primitive.step (b:=B₁) (y:=y) hj)
  have price := count_trail p (edges q₀.order.R) (fun j => |g j - t j|) zero_le_one
    (fun j h => (d j h).1) (fun j h out => by
      rw [(d j h).2 (fun e => out (edges_iff.mpr e)),sub_self,abs_zero])
  have v : (∑ j ∈ Finset.range W.length, |g j - t j|) ≤ (w.g:ℝ) :=
    price.trans (by rw [mul_one]; exact_mod_cast cnt)
  exact (change_cost _ g t).trans (add_le_add vary (mul_le_mul_of_nonneg_left v (by norm_num)))

end
end CoulombR12.MixedPins
