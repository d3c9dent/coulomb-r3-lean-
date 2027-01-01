import CoulombR12.Unforced.Tails

/-! The impulse and its two tail bounds at a central reading, with orientation fixed by the tested label. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unforced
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
open TreeVolume
open Primitive (Signal Accurate full)
open Flight (Billed)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
open scoped Interval
variable {p : RoughPin} {z : PhasePoint} {g : ℝ → R3} {P : Density T}
    {τ Q y₀ u ξ : ℝ} {U : Pins.Calibration} {K₀ : KeplerSolution}
    {r₀ : LocalEdge B} {H : Force T}
attribute [local irreducible] Force.go

open Comparison (Facts strongPin)
open Passages.Angles
variable (h : Stopped F w A D Z Λ w₀ hn hc x)
    (facts : Facts cal w A B) (strong : strongPin B T A r₀)

def Beam (F : FlowData a T) (cal : Calibration F.base) (w : Coordinates.Range)
    (A : Graph.Settings) (M C : ℝ) (n : ℕ) :=
  ∀ {B : GroupSystem n} {x : Free n}, Strong.IsOrbit F.extended x.val B.t₁ B →
    Facts cal w A B → ∀ e : LocalEdge B, strongPin B T A e →
    Angles.secondary e (cell T F.C) ≤ 1 → ∀ t ∈ Icc (-A.Tbar) B.t₁,
    Rays.central e M t → Ends T n C (max t 0)
      (Kick.force n T (Kick.token B e.left e.right t))

theorem beam (F : FlowData a T) {cal : Calibration F.base} (w : Coordinates.Range)
    (A : Graph.Settings) (supply : cal.Supply.{0} w.β) (bt : A.Tbar ≤ 1) (mp : 0 ≤ M) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Beam F cal w A M C n := by
  obtain ⟨R,hR,N₀,run⟩ := Calibration.hard supply A.tp bt A.ap
    (show 0 ≤ cal.C*(1+M) by positivity [cal.Cp])
  filter_upwards [eventually_ge_atTop (Kick.budget (Rays.gauge cal) 1 R)] with C c
  have b := Kick.enough hR c
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop N₀] with n ge
  intro B x o facts e strong k t ht m
  have phys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := o
  rw [←o.physical.size] at ge ⊢
  obtain ⟨ap,iso,sig⟩ := facts.edges e strong
  have tm : max t 0 ∈ Icc 0 B.t₁ :=
    ⟨le_max_right ..,max_le ht.2 (by obtain ⟨P,_⟩ := ap;exact P.htau.1.trans P.htau.2)⟩
  obtain ⟨lo,hi,width,K,zt,zn,zx,zv,mass,_,right,left⟩ :=
    run phys facts.groups e iso k ge strong sig t ht (Rays.bound ap m tm.2)
  obtain ⟨P,_⟩ := ap
  have launch := Rays.phase (T:=T) P tm o.2.1 zt zn zx zv
  rw [zn] at mass right left
  rw [←Rays.displacement] at width
  have ray : Kick.Ray B.N T (Rays.gauge cal) R e.initialScale (Kick.token B e.left e.right t) K := by
    refine ⟨launch,?_,?_,width,mass,right,left⟩
    · rw [Kick.token_speed];exact lo
    rw [Kick.token_speed];exact hi
  exact one_sided ray b

include h facts strong in
theorem fired (u : Beam F cal w A M C n) (q : Rays.Ready F cal w A Λ M C n)
    (ht : t ∈ Icc (-A.Tbar) B.t₁) (m : Rays.central r₀ M t)
    (e : s(r₀.left,r₀.right) = s(i,j)) :
    Rays.Impulse B a T C i j (Kick.token B i j t) ∧
    Ends T n C (max t 0) (Kick.force n T (Kick.token B i j t)) := by
  refine ⟨(Rays.emit h facts strong q ht m e).1,?_⟩
  have s := Rays.secondary h facts strong q.small q.tol (by rw [h.setup.size];exact q.dates)
  have l := u h.orbit facts r₀ strong s t ht m
  rcases Sym2.eq_iff.mp e with z|z
  · rw [z.1,z.2] at l;exact l
  rw [z.1,z.2] at l
  rw [←Kick.flip_token,Kick.flip_force]
  exact l.neg

end
end CoulombR12.Unforced
