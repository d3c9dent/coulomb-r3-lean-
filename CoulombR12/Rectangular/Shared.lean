import CoulombR12.Rectangular.Packing
import CoulombR12.Exceptional.CompactClass

/-! R12 shared velocities in the singular-value formulation, with the admissible subinterval and the candidate-dependent target. -/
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

variable {D : ℝ} {l : Launch} {Z : ℝ → R3} {I J : Set ℝ} {S₀ : Set R3}
  {K : Set PhasePoint} {Y Y' : Piece} {j j' u₁ u₂ : R3} {e : Site}

abbrev Choice := Curve × Part

def choices (T D : ℝ) : Set Choice :=
  curves D ×ˢ Icc 0 T ×ˢ Icc 0 T ×ˢ closedBall (0:PhasePoint) D

theorem choices_compact (T : ℝ) (dn : 0 ≤ D) : IsCompact (choices T D) :=
  (curves_compact dn).prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall ..)))

def sectionSet (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (J : Set ℝ)
    (e : Site) (h : Choice) :=
  {v | ∃ t ∈ Icc 0 T ∩ J, t ∈ spanI h.2 ∧ smallHit P K R d D p e (part h.1 h.2) v t}

def qualified (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (J : Set ℝ)
    (e : Site) (h : Choice) : Prop :=
  fitsPart P D p h.1 h.2 ∧ p^(0.000025:ℝ) ≤ (velocities R).real (sectionSet P K R d D p J e h)

/-- The choice of target and interval is existential after the launch velocity. -/
def shared (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (J : Set ℝ) :=
  {e : Site | e.1.1 ∈ Icc 0 T ∧ ‖e.2‖ ≤ R ∧
    ∃ h ∈ choices T D, qualified P K R d D p J e h}

theorem shared_closed (P : Density T) (tn : 0 ≤ T) (k : IsClosed K) (R d p : ℝ)
    (dn : 0 ≤ D) (j : IsClosed J) : IsClosed (shared P K R d D p J) := by
  let E := {x : (Site × Choice) × R3 | x.2 ∈ sectionSet P K R d D p J x.1.1 x.1.2}
  have m : IsClosed E := by
    refine project (E:={x : ((Site × Choice) × R3) × ℝ | x.2 ∈ spanI x.1.1.2.2 ∧
      smallHit P K R d D p x.1.1.1 (part x.1.1.2.1 x.1.1.2.2) x.1.2 x.2})
      ((isCompact_Icc (a:=(0:ℝ)) (b:=T)).inter_right j) ?_
    have q : Continuous (fun x : ((Site × Choice) × R3) × ℝ =>
        part x.1.1.2.1 x.1.1.2.2) :=
      continuous_fst.fst.snd.snd.snd.snd.prodMk continuous_fst.fst.snd.fst
    exact ((isClosed_le continuous_fst.fst.snd.snd.fst continuous_snd).inter
      (isClosed_le continuous_snd continuous_fst.fst.snd.snd.snd.fst)).inter
        (smallHit_closed P tn k R d D p continuous_fst.fst.fst q
          continuous_fst.snd continuous_snd)
  have g : ∀ z ∈ E, z.2 ∈ closedBall (0:R3) R := by
    rintro z ⟨t,_,_,h⟩
    exact mem_closedBall_zero_iff.mpr h.1
  have b := closed_section (velocities R) (isCompact_closedBall ..) m g (p^(0.000025:ℝ))
  have good : IsClosed {x : Site × Choice | qualified P K R d D p J x.1 x.2} :=
    (fitsPart_closed P dn p continuous_snd.fst continuous_snd.snd).inter b
  exact (isClosed_Icc.preimage continuous_fst.fst).inter
    ((isClosed_le continuous_snd.norm continuous_const).inter (project (choices_compact T dn) good))

lemma subset_crowd (P : Density T) (K : Set PhasePoint) (R d D p : ℝ)
    {I J : Set ℝ} (s : I ⊆ J) : shared P K R d D p I ⊆ crowd P K R d D p J := by
  rintro e ⟨a,b,h,_,g,f⟩
  refine ⟨a,b,part h.1 h.2,g.2.bounds,f.trans (measureReal_mono ?_)⟩
  rintro v ⟨t,ht,_,r⟩
  exact ⟨t,⟨ht.1,s ht.2⟩,r⟩

theorem short_closure (h : Short P J) : Short P (closure J) := by
  intro s hs t ht
  have a (x) (hx : x ∈ J) : |x-s| ≤ Local.localTime P.M := by
    have z : IsClosed {y : ℝ | |x-y| ≤ Local.localTime P.M} :=
      isClosed_le ((continuous_const (y:=x)).sub continuous_id).abs continuous_const
    exact closure_minimal (s:=J) (fun y hy => h y hy x hx) z hs
  have z : IsClosed {x : ℝ | |x-s| ≤ Local.localTime P.M} :=
    isClosed_le (continuous_id.sub (continuous_const (y:=s))).abs continuous_const
  exact closure_minimal (s:=J) (fun _ hx => a _ hx) z ht

/-- R12 shared velocities. The launch site need only satisfy the upper
density bound. No lower bound on its local pair integral is used. -/
theorem sharedlemma (P : Density T) (tn : 0 ≤ T) (R : ℝ) (dn : 0 ≤ D) (dp : 0 < d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ K : Set PhasePoint, IsClosed K →
    ∀ J : Set ℝ, Short P J → ∀ l : Launch, l.1 ∈ Icc 0 T →
    localDensity P K R (d/2) (radius P R D p) l ≤ p^(2-1/50:ℝ) →
    let U := Prod.mk l ⁻¹' shared P K R d D p J
    volume U ≠ ⊤ ∧ volume.real U ≤ packConstant R * p^(1.08-2*(1/40000):ℝ) := by
  filter_upwards [broad P tn R d dn,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos dp))] with p h l K k J j q a b
  rw [show (2-1/50:ℝ) = 1.98 by norm_num] at b
  rw [show (1.08-2*(1/40000):ℝ) = 1.07995 by norm_num]
  obtain ⟨n,g⟩ := h (le_of_lt l) K k _ isClosed_closure (short_closure j) q a b
  have u := preimage_mono (f:=Prod.mk q) (subset_crowd P K R d D p (subset_closure (s:=J)))
  exact ⟨ne_top_of_le_ne_top n (measure_mono u),(measureReal_mono u n).trans g⟩

end
end CoulombR12.Rectangular
