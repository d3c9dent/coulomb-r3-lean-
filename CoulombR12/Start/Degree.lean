import CoulombR12.Start.Values

/-! Two incident heavy graph edges must both be physical, even when
the mark itself has a small physical mass. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}

open Passages.Individual
variable {P : GroupSystem n} {e f : LocalEdge P} {r₀ : Graph.Settings}

open CoulombR12.Opening
variable {w₀ : Sym2 (Fin n) → ℝ} {h₃ : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {J₀ : Finset (Sym2 (Fin n))} {b₀ σ : ℝ}

open SimpleGraph
variable {l : Fin n} {D₀ : SimpleGraph (Fin n)} {x₀ : ℝ}

theorem physical_of_next (a : Exact F r₀ y w₀) (q : lone F r₀.ψ r₀.A y)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (w : x₀ ≤ w₀ s(i,j)) (z : (n:ℝ)^Start.heavy ≤ w₀ s(i,l)) :
    x₀ ≤ Start.W (original F.extended) n r₀.A y s(i,j) := by
  have t : ¬mark (background F) n r₀.ψ (y i) (y j) := by
    intro e
    have g := q i j l ij il jl e
    rw [a _ _ il,amount,ite_eq_right g.1] at z
    exact g.2 ⟨il,z⟩
  rw [a _ _ ij,amount,ite_eq_right t] at w
  exact w

theorem degree (a : Exact F r₀ y w₀) (q : lone F r₀.ψ r₀.A y)
    (b : Start.Good (original F.extended) n r₀.A b₀ σ y) : Two w₀ n := by
  intro D H he v
  by_contra! h
  rw [←card_neighborFinset_eq_degree] at h
  obtain ⟨i,hi,j,hj,d,hd,ij,id,jd⟩ := Finset.two_lt_card.mp h
  have aux (x z : H.verts) (hx : x ∈ H.coe.neighborFinset v)
      (hz : z ∈ H.coe.neighborFinset v) (xz : x ≠ z) :
      Start.high (original F.extended) n r₀.A Start.heavy y v.val x.val := by
    have ex : H.Adj v x := (H.coe.mem_neighborFinset _ _).mp hx
    have ez : H.Adj v z := (H.coe.mem_neighborFinset _ _).mp hz
    have d := (H.adj_sub ex).ne
    exact ⟨d,physical_of_next a q d (H.adj_sub ez).ne (fun e => xz (Subtype.ext e))
      (he _ ex) (he _ ez)⟩
  have r := aux d i hd hi id.symm
  exact b.2.2 ⟨v.val,i.val,j.val,d.val,Or.inl
    ⟨fun e => ij (Subtype.ext e),r.1.symm,fun e => id (Subtype.ext e.symm),
      fun e => jd (Subtype.ext e.symm),aux i j hi hj ij,aux j i hj hi ij.symm,r⟩⟩

theorem matching (a : Exact F r₀ y w₀) (q : lone F r₀.ψ r₀.A y)
    (g : Start.Good (original F.extended) n r₀.A b₀ σ y) (nl : 1 ≤ (n:ℝ))
    (bb : Start.heavy ≤ b₀) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (w : (n:ℝ)^b₀ ≤ w₀ s(i,j)) (z : (n:ℝ)^b₀ ≤ w₀ s(i,l)) : False := by
  have v := Real.rpow_le_rpow_of_exponent_le nl bb
  exact g.1 ⟨i,j,l,jl,⟨ij,physical_of_next a q ij il jl w (v.trans z)⟩,
    ⟨il,physical_of_next a q il ij jl.symm z (v.trans w)⟩⟩
end
end CoulombR12.Initial
