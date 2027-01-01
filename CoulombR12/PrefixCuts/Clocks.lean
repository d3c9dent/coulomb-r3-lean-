import CoulombR12.PrefixCuts.Boundary

/-! A common pin time on one retained edge requires only its own anchor, for paired edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixCuts
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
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
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Cuts (exponent)
open Successive
open PrefixVolume (Presented)
open FixedCoordinates (Prepared)
set_option maxRecDepth 4096

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ t'₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
variable (r₁ : Presented w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (r₂ : Presented w cal₀ A Λ β d M ε D Z k b i q₀ m o v₂ t'₀ U Y₀ Q)


variable (a₁ : Related α root use v₁ (scene q₀ i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁)
    (a₂ : Related α root use v₂ (scene q₀ i v₂ t'₀ U Y₀) (boxScaleP0 n v) Q y₂)

include r₁ in
lemma reading (a : Fits α use v₁ (scene q₀ i v₁ t₀ U Y₀))
    (j : Ed q₀) (eq : j.val = s(x,y)) :
    let c := scene q₀ i v₁ t₀ U Y₀
    pin (atEdge α use v₁ c j) = activeTime c x y := by
  intro c
  by_cases m : q₀.order.R.Adj x y
  · have f : paired q₀ j := by rw [paired,eq]; exact m
    have e : c.L.anchor (α.child j) = c.L.anchor x := by
      rcases Sym2.eq_iff.mp ((α.names j).symm.trans eq) with ⟨a,_⟩|⟨a,_⟩
      · rw [a]
      rw [a]; exact (r₁.pay.1.tree.same m).symm
    rw [activeTime,ite_eq_left (show c.R.Adj x y from m),atEdge]
    split
    · rw [e,pin,max_eq_left (show 0 ≤ c.L.anchor x from le_max_right ..)]
    next d => exact (a j (by_contra fun k => d ⟨f,k⟩) f).symm.trans e
  have t : c.t s(x.val,y.val) = v₁ j := by
    have p := put_eq v₁ j
    rw [label,eq] at p
    exact p
  have no : ¬paired q₀ j := by rw [paired,eq]; exact m
  rw [activeTime,ite_eq_right (show ¬c.R.Adj x y from m),t,atEdge,
    ite_eq_right (fun h => no h.1)]

include r₁ in
lemma clock_range (bar : A.Tbar ≤ 1) (α : Orientation q₀) (use : Set (Ed q₀)) (j : Ed q₀) :
    atEdge α use v₁ (scene q₀ i v₁ t₀ U Y₀) j ∈ Icc (-2) P.t₁ := by
  unfold atEdge
  split
  · exact ⟨le_trans (by norm_num : (-2:ℝ) ≤ 0) (le_max_right ..),r₁.fits _⟩
  obtain ⟨_,_,_,h,f⟩ := r₁.pay
  rw [←put_eq v₁ j]
  exact ⟨BridgeEstimates.at_time bar h.toPrepared f _ (r₁.member j),f.times h.data _ (r₁.member j)⟩

include r₁ r₂ in
lemma common_reading (α : Orientation q₀) (use : Set (Ed q₀)) (j : Ed q₀)
    (name : j.val = s(x,y)) (ht : v₁ j = v₂ j)
    (ha : q₀.order.R.Adj x y → (scene q₀ i v₁ t₀ U Y₀).L.anchor x =
      (scene q₀ i v₂ t'₀ U Y₀).L.anchor x) :
    atEdge α use v₁ (scene q₀ i v₁ t₀ U Y₀) j =
      atEdge α use v₂ (scene q₀ i v₂ t'₀ U Y₀) j := by
  unfold atEdge
  split
  next h =>
    have k : q₀.order.R.Adj x y := by
      have k := h.1
      rw [paired,name] at k
      exact k
    rcases Sym2.eq_iff.mp ((α.names j).symm.trans name) with ⟨a,_⟩|⟨a,_⟩
    · rw [a,ha k]
    rw [a,← r₁.pay.1.tree.same k,← r₂.pay.1.tree.same k,ha k]
  exact ht

end
end CoulombR12.PrefixCuts
