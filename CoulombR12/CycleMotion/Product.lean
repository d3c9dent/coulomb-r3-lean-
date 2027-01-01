import CoulombR12.CycleMotion.Exchange

/-! Reorientation changes the signs of both coordinates of an atom, preserving its value. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMotion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleLocal
open Spread (stem stem_cut liftOut lift_mp lift_inj Layout)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {S : Finset V}

open Spread (atom begin_stem)
variable (F : FlowData a T) (H : V → Force T) {t : I → ℝ}

def edge (p q s : ℝ) (P : V → PhasePoint) (u v : V) :=
  atom 1 p q (orbit F.toDensity (H u) s (P u) - orbit F.toDensity (H v) s (P v))

lemma flip (k : s(u,v) = s(i,j)) (p q s : ℝ) (P : V → PhasePoint) :
    edge F H p q s P u v = edge F H p q s P i j := by
  rcases Sym2.eq_iff.mp k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  unfold edge atom
  simp only [indicator,Lag.box_mem,Prod.fst_sub,Prod.snd_sub]
  rw [norm_sub_rev (orbit F.toDensity (H u) s (P u)).1,
    norm_sub_rev (orbit F.toDensity (H u) s (P u)).2]

lemma pin_eq (h : Layout D I) (u v : V) (i : I) (p q : I → ℝ) (b d r : ℝ) :
    let k := (h.reindex u v i).val
    atom 1 (p i) (q i) ((readout h F H t P).1 i) =
      atom 1 (h.extend u v p b k) (h.extend u v q d k)
        (diff F H (stem h.tree u v) (h.extend u v t r) P k) := by
  simp only [at_index,h.extend_at,diff]
  exact flip F H (h.reindex_eq u v i).symm ..

lemma full_product (h : Layout D I) (u v : V) (p q : I → ℝ) (b d r : ℝ) :
    (∏ i, atom 1 (p i) (q i) ((readout h F H t P).1 i)) *
        edge F H b d r P u v =
      ∏ i, atom 1 (h.extend u v p b i) (h.extend u v q d i)
        (diff F H (stem h.tree u v) (h.extend u v t r) P i) := by
  rw [h.product u v]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun i _ => pin_eq F H h u v i p q b d r
  simp only [edge,diff,h.extend_root,begin_stem]

end
end CoulombR12.CycleMotion
