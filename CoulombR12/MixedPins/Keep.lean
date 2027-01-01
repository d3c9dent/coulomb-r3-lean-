import CoulombR12.MixedPins.Intense

/-! The three deletion procedures leave every physical hard edge of the selected graph in the forest. -/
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

open Moments (Lane absoluteCost)
open PinMoment (threshold)
variable (delta : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (lane : Lane cal A w Λ d M i P)
    {j₂ : Sym2 H.verts}


variable (ok : room w cal₀ A n)
    (big : hard F.base A (edge H hn hc j₂))
    (lab : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (hi : i ≤ w.g)
open Restoration (deleted_bill)

include lab delta term in
lemma clash (e f : LocalEdge P) (l : hard F.base A e) (r : hard F.base A f)
    (t : e.Adj f) : False := by
  obtain ⟨_,_,_,u⟩ := lab.actual
  have c : 1+w.p.deltaStar ≤ 7/10+7/10 := by
    have m := w.p.hlam_lt
    norm_num at m
    linarith [w.p.hdelta_lt]
  have y := ((u.endpoint delta term).2.2.pairs _ _ t).trans
    (Real.rpow_le_rpow_of_exponent_le lab.data.jump.one c)
  rw [Real.rpow_add P.hN] at y
  have pn := P.hN
  unfold hard at l r
  exact y.not_gt (mul_lt_mul l r.le (by positivity) (lt_trans (by positivity) l).le)

include r₀ lab delta term hi big in
lemma recorded {l : List (Move H.verts)} {j t : ℕ}
    (f : Book c.L c.R (Ordering.price w F.base A k i H q₀.order.forest hn hc) I j l t)
    (mem : j₂ ∈ covered l) (t₁ : t ≤ w.J) : False := by
  obtain ⟨r,hr,u,_,mv,_,d₀,_⟩ := Restoration.read_book f f mem
  have pn := lab.data.jump.one
  have up : P.N^(7/10:ℝ) < Ordering.cost F.base A H hn hc j₂ :=
    lt_of_lt_of_le big (lab.data.setup.physical lab.data.test _)
  cases u with
  | weak e' =>
    have eq : j₂ = e' := Finset.mem_singleton.mp mv
    subst e'
    have a := (Scales.bounds w i r).1
    exact up.not_ge (le_trans d₀ (Real.rpow_le_rpow_of_exponent_le pn (by linarith)))
  | ordinary e' r' =>
    have eq : j₂ = e' := Finset.mem_singleton.mp mv
    subst e'
    have p := (Scales.greatest w i r).trans (r₀.lo.trans r₀.hi)
    exact up.not_ge (le_trans d₀.1 (Real.rpow_le_rpow_of_exponent_le pn (by linarith)))
  | group W =>
    obtain ⟨C,g,_,_⟩ := d₀ _ mv
    obtain ⟨f,h,ne,adj⟩ := PinMoment.beside (hn:=hn) (hc:=hc) g.loop g.mem
    have d := r₀.regular.data
    have m := d.lane i hi lab.data (lab.tests i hi)
    have u := d.bounds i hi r (hr.trans_le t₁)
    rw [←lab.data.size] at u
    exact clash delta term lab _ _ big (lt_of_lt_of_le big (g.min_mass m u h ne)) adj

include r₀ a₁ delta term big ok in
theorem retained (e : j₂ ∈ H.coe.edgeSet) : j₂ ∈ q₀.order.forest.edgeSet := by
  by_contra h
  obtain ⟨leg,_,_,lab,r⟩ := a₁.real.pay
  let c := scene q₀ i (times g₁) t₀ U Y₀
  obtain ⟨_,p⟩ := r.gen.record.legal r.gen.sound i (putTimes q₀ (times g₁)) t₀ U Y₀
  have len := leg.erased.len
  have j := deleted_bill (c:=c) (j₁:=j₂) e h
  rcases Finset.mem_union.mp j with l|l
  · exact recorded (c:=c) (q₀:=q₀) r₀ delta term big lab r.index p.outer l
      ((Nat.le_add_right ..).trans len)
  rcases Finset.mem_union.mp l with a|a
  · have m := r₀.regular.data.lane _ r.index lab.data (lab.tests _ r.index)
    have t : room w cal₀ A P.N := by rw [lab.data.size]; exact ok
    have t₁ : c.π.middle = some j₂ := by simpa using a
    exact cannot_choose m t big (r.extra _ t₁)
  exact recorded (c:=c) (q₀:=q₀) r₀ delta term big lab r.index p.inner a len

end
end CoulombR12.MixedPins
