import CoulombR12.CutWindow.Cut

/-! Index the simple internal tree path closed by an omitted label. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutPath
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
open Restoration (linkAt no_repeat)
open WindowTest (Ring)
open VelocityTest (code)
variable {N i l m : ℕ} {p : Sym2 (Fin n)} {u x y : a₀.J.verts} {a₁ : Ed a₀.q}

structure Line (a₀ : Route w H) (N : ℕ) where
  len : ℕ
  f : ℕ → a₀.J.verts
  bound : len ≤ N
  two : 2 ≤ len
  inj : InjOn f (Iic len)
  adj : ∀ i < len, a₀.q.tree.Adj (f i).val (f (i+1)).val
  main : a₀.J.coe.Adj (f 0) (f len)
  missing : ¬ a₀.q.tree.Adj (f 0).val (f len).val

variable (d₀ : Line a₀ N)

def vertex (d₀ : Line a₀ N) (i : ℕ) := code a₀ (d₀.f i)
def chord (d₀ : Line a₀ N) := s(vertex d₀ 0,vertex d₀ d₀.len)

lemma build (size : (graphOf a₀).edgeSet.ncard ≤ N)
    (adj : a₀.J.coe.Adj x y) (om : ¬a₀.q.tree.Adj x.val y.val) :
    ∃ d₀ : Line a₀ N, d₀.f 0 = x ∧ d₀.f d₀.len = y := by
  obtain ⟨W,path⟩ := (a₀.held.connect x.val x.property y.val y.property).exists_isPath
  let f : ℕ → H.verts := W.getVert
  have start : f 0 = x.val := W.getVert_zero
  have stop : f W.length = y.val := W.getVert_length
  have s₁ : InjOn f (Iic W.length) := path.getVert_injOn
  have e (i : ℕ) (h : i < W.length) : a₀.q.tree.Adj (f i) (f (i+1)) :=
    (W.adj_getVert_succ h).1
  have m (i : ℕ) (h : i < W.length) : linkAt f i ∈ a₀.J.edgeSet :=
    (W.adj_getVert_succ h).2
  have inside (i : ℕ) (hi : i ≤ W.length) : f i ∈ a₀.J.verts := by
    rcases hi.eq_or_lt with rfl|h
    · rw [stop];exact y.property
    exact a₀.J.edge_vert (show a₀.J.Adj (f i) (f (i+1)) from m i h)
  have len : W.length ≤ N := by
    have sub : (Finset.range W.length).image (linkAt f) ⊆
        (internal a₀).image Subtype.val := by
      intro u h
      obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp h
      have p := Finset.mem_range.mp k
      exact Finset.mem_image.mpr ⟨⟨linkAt f i,e i p⟩,(Seeds.inside_mem _).mpr (m i p),rfl⟩
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn (no_repeat s₁),Finset.card_range] at card
    exact card.trans (Finset.card_image_le.trans (Seeds.size size))
  have two : 2 ≤ W.length := by
    have nz : W.length ≠ 0 := fun l => adj.ne (Subtype.ext
      (start.symm.trans ((congrArg f l.symm).trans stop)))
    have no : W.length ≠ 1 := by
      intro z
      have a := e 0 (by omega)
      rw [z] at stop
      exact om (by simpa only [start,zero_add,stop] using a)
    omega
  let g (i : ℕ) : a₀.J.verts := if h : i ≤ W.length then ⟨f i,inside _ h⟩ else y
  have fg {i : ℕ} (h : i ≤ W.length) : (g i).val = f i := by simp [g,h]
  have a : g 0 = x := Subtype.ext ((fg (Nat.zero_le _)).trans start)
  have b : g W.length = y := Subtype.ext ((fg le_rfl).trans stop)
  refine ⟨⟨W.length,g,len,two,?_,?_,by rwa [a,b],by rwa [a,b]⟩,a,b⟩
  · intro i s j t h
    exact s₁ s t ((fg s).symm.trans ((congrArg Subtype.val h).trans (fg t)))
  intro i h
  rw [fg h.le,fg h]
  exact e i h

end
end CoulombR12.CutPath
