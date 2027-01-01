import CoulombR12.Rectangular.Columns

/-! The full rectangular matrix of the return test and its uniform bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rectangular
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {l : Launch} {e : Site} {j : R3}

def field (P : Density T) (l : Launch) :=
  selfField P.f (max 0 (min T l.1)) l.2

lemma at_launch (P : Density T) (h : l.1 ∈ Icc 0 T) :
    field P l = selfField P.f l.1 l.2 := by
  rw [field,min_eq_right h.2,max_eq_right h.1]

lemma field_cont (P : Density T) (tn : 0 ≤ T) : Continuous (field P) := by
  exact P.ce.comp_continuous
    (((continuous_const.max (continuous_const.min continuous_fst))).prodMk continuous_snd)
    (fun l => ⟨⟨le_max_left ..,max_le tn (min_le_left ..)⟩,mem_univ _⟩)

/-- The columns in (exception:mat) are B, A(u-v)-B E(a,x), and
the velocity difference from the comparison flight launched at z. -/
def matrix (P : Density T) (e : Site) (v : R3) (z : PhasePoint) (t : ℝ) :=
  let B := blockB P e.1.1 t (e.1.2,v)
  combine B (blockA P e.1.1 t (e.1.2,v) (e.2-v) - B (field P e.1))
    (jump P e.1 v z t)

lemma formula (P : Density T) (ha : a ∈ Icc 0 T) (t : ℝ) (x u v : R3) (z : PhasePoint)
    (h : Five) :
    matrix P ((a,x),u) v z t h =
      blockB P a t (x,v) h.fst + h.snd.fst •
        (blockA P a t (x,v) (u-v) - blockB P a t (x,v) (selfField P.f a x)) +
      h.snd.snd • ((P.move a t (x,v)).2 - (P.move 0 t z).2) := by
  unfold matrix
  rw [at_launch (l:=(a,x)) P ha]
  rfl

theorem matrix_cont {X : Type*} [TopologicalSpace X] (P : Density T) (hn : 0 ≤ T)
    {e : X → Site} {v : X → R3} {z : X → PhasePoint} {t : X → ℝ}
    (ce : Continuous e) (cv : Continuous v) (cz : Continuous z) (ct : Continuous t) :
    Continuous (fun i => matrix P (e i) (v i) (z i) (t i)) := by
  apply continuous_clm_apply.mpr
  intro h
  have vel := blockB_cont P hn ce.fst.fst ct (ce.fst.snd.prodMk cv) (continuous_const (y:=h.fst))
  have a := blockA_cont P hn ce.fst.fst ct (ce.fst.snd.prodMk cv) (ce.snd.sub cv)
  have b := blockB_cont P hn ce.fst.fst ct (ce.fst.snd.prodMk cv) ((field_cont P hn).comp ce.fst)
  have j := jump_cont P ce.fst cv cz ct
  exact (vel.add ((continuous_const (y:=h.snd.fst)).smul (a.sub b))).add
    ((continuous_const (y:=h.snd.snd)).smul j)

def cap (P : Density T) (R D : ℝ) :=
  growth P + (growth P*(2*R) + growth P*P.M) + ((R+P.M*T)+(D+P.M*T))

lemma cap_nn (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ d) : 0 ≤ cap P R d := by
  have := growth_pos P
  have := P.m_nonneg
  unfold cap
  positivity

theorem bounded (ha : e.1.1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hu : ‖e.2‖ ≤ R) (hv : ‖v‖ ≤ R) (hz : ‖z.2‖ ≤ d)
    (h : Five) (hh : ‖h‖ ≤ 1) : ‖matrix P e v z t h‖ ≤ cap P R d := by
  obtain ⟨m,n,k⟩ := five_bound h
  have u := growth_pos P
  have w := (norm_sub_le e.2 v).trans ((add_le_add hu hv).trans_eq (two_mul _).symm)
  have zero := left_mem_Icc.mpr (ha.1.trans ha.2)
  have b : ‖field P e.1‖ ≤ P.M := by rw [at_launch P ha];exact P.be _ ha _
  have j : ‖jump P e.1 v z t‖ ≤ (R+P.M*T)+(d+P.M*T) :=
    (norm_sub_le ..).trans (add_le_add (P.speed (z:=(e.1.2,v)) ha ht hv) (P.speed zero ht hz))
  change ‖combine _ _ _ h‖ ≤ _
  rw [combine_apply]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans (add_le_add ?_ ?_)) ?_
  · exact (blockB_bound P ha ht _ _).trans (mul_le_of_le_one_right u.le (m.trans hh))
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (n.trans hh)).trans
      ((norm_sub_le ..).trans (add_le_add
        ((blockA_bound P ha ht _ _).trans (mul_le_mul_of_nonneg_left w u.le))
        ((blockB_bound P ha ht _ _).trans (mul_le_mul_of_nonneg_left b u.le))))
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (k.trans hh)).trans j

end
end CoulombR12.Rectangular
