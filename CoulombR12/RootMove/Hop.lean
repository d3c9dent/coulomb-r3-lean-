import CoulombR12.RootMove.Step

/-! A volume-preserving comparison chart at every internal vertex with a uniform bound depending only on path length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RootMove
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open Interior (innerLaw)
open Specification (Route Seat)
open TreeVolume (project pack pre)
open Returns (Force growth growth_pos growth_one)
open CoreForce (Follows)
open KeplerVolume (clock)
open DoubleVisit (ValidPin)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move Force.go
variable {a σ d v r q B : ℝ} {w : Coordinates.Range} {F : FlowData a σ} {n : ℕ}
    {H : Full n} {a₀ : Route w H} {P : GroupSystem n} {V : Fin n → Force σ}
    {x₀ y₀ : H.verts} {j : Ed a₀.q}
    {v₁ : Times a₀.q} {y₁ : Phases (Ed a₀.q) × PhasePoint}

variable {g : Space a₀} {t s : ℝ}
    (start : x₀ ∈ a₀.J.verts)
    (stop : y₀ ∈ a₀.J.verts)
    (mj : j ∈ internal a₀)
    (e₁ : j.val = s(x₀,y₀))
variable (h : DataAt F a₀ P V v r g)
    {f : Chart a₀} {l N : ℕ}
    (size : (graphOf a₀).edgeSet.ncard ≤ N)

include start stop in
lemma next (j : ↥(internal a₀)) (e : j.val.val = s(x₀,y₀))
    (u : controls F V a₀ v x₀ l f) :
    controls F V a₀ v y₀ (l+1) (hop F V f x₀ y₀ j) := by
  intro P g r h
  let t := stamp a₀ σ j g.2
  let U := V x₀.val
  let W := V y₀.val
  let z := U.go F.toDensity 0 t (f.run g)
  let q := z + relative j y₀ g.2
  have ht := (at_pin h j).2
  have k := date_in F j g.2
  have a : dist z (history P t x₀.val) ≤ growth F.toDensity*(step F l*r)+r :=
    DoubleVisit.propagated h.actual (h.near x₀ start) ht (u h)
  have b := dist_add_add_le z (relative j y₀ g.2) (history P t x₀.val)
    (history P t y₀.val - history P t x₀.val)
  rw [add_sub_cancel] at b
  have c : dist q (history P t y₀.val) ≤ growth F.toDensity*(step F l*r)+r+4*r :=
    b.trans (add_le_add a (along h j e))
  have d := W.dist_go F.toDensity k F.origin q (history P t y₀.val)
  have m := h.near y₀ stop t ht _ (left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [dist_comm] at m
  change dist (W.go F.toDensity t 0 q) _ ≤ _
  refine (dist_triangle ..).trans ((add_le_add
    (d.trans (mul_le_mul_of_nonneg_left c (growth_pos _).le)) m).trans_eq ?_)
  rw [step]
  unfold Returns.growth
  ring

include start stop in
lemma cross (e : a₀.q.tree.Adj x₀ y₀)
    (u : controls F V a₀ v x₀ l f) :
    ∃ g, controls F V a₀ v y₀ (l+1) g := by
  let j : Ed a₀.q := ⟨s(x₀,y₀),e⟩
  have m := (Seeds.inside_mem j).mpr (a₀.held.internal start stop e)
  exact ⟨_,next start stop ⟨j,m⟩ rfl u⟩

lemma enlarge (u : controls F V a₀ v x₀ l f) (m : l ≤ N) :
    controls F V a₀ v x₀ N f :=
  fun {_ _ _} h => (u h).trans (mul_le_mul_of_nonneg_right (step_inc F m) h.pos)

include stop size in
theorem reach (F : FlowData a σ) (V : Fin n → Force σ) (v : ℝ) :
    ∃ f, controls F V a₀ v y₀ (N+1) f := by
  have s : controls F V a₀ v a₀.origin 0 (startAt F V a₀) := initial F V a₀ v
  by_cases h : a₀.origin = y₀
  · subst y₀
    exact ⟨_,enlarge s (Nat.zero_le _)⟩
  obtain ⟨z,j,_,e,u,r⟩ := VelocityPath.select_last size a₀.stay stop h
  obtain ⟨i,b,f,p⟩ := r (fun i x => ∃ f, controls F V a₀ v x i f) ⟨_,s⟩
    (fun _ _ x y d _ _ m => m.elim fun _ w => cross x y d w)
  have l : a₀.q.tree.Adj z y₀ := show s(z,y₀) ∈ a₀.q.tree.edgeSet from e ▸ j.property
  obtain ⟨g,w⟩ := cross u stop l p
  exact ⟨g,enlarge w (Nat.succ_le_succ b)⟩

end
end CoulombR12.RootMove
