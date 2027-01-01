import CoulombR12.ForceGap.Compare
import CoulombR12.Jump.Leg
import CoulombR12.Hard.Physical
import CoulombR12.PinDensity.Marked

/-! Stability of each true trajectory with its core impulse credited at the pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SignedFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move

def charge (B : VlasovBackground) (P : GroupSystem n) (i : Fin n) :=
  bulkRemainderIntegrand B P i ∅

lemma charge_cont (ph : Actual B P) (i : Fin n) :
    ContinuousOn (charge B P i) (Icc 0 P.t₁) := by
  obtain ⟨_,_,_,_,s₀,g⟩ := ph.sys
  rw [g.2.2.2.1]
  exact continuousOn_bulkRemainderIntegrand g i ∅

def leg (ph : Actual B P) (i : Fin n) : RoughLeg (Icc 0 P.t₁) B.E (charge B P i) where
  x := P.x i
  v := P.v i
  continuous_x := Restoration.one_x ph.ph i
  continuous_v := by rw [←ph.ph.zero];exact P.hv_cont _
  field_integrable := fun _ ha _ hb =>
    ((Restore.fc ph.ph ph.stop i).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  x_equation := fun t ht u hu => P.hx_int i _ (ph.ph.zero.symm ▸ ht) _ (ph.ph.zero.symm ▸ hu)
  v_equation := by
    intro s hs t ht
    obtain ⟨_,_,_,_,s₀,g⟩ := ph.sys
    have d := g.2.2.2.1
    rw [physical_v_sub_eq g i (d ▸ hs) (d ▸ ht)]
    apply intervalIntegral.integral_congr
    intro x _
    simp [charge,bulkRemainderIntegrand]

def guide (F : FlowData a T) (hs : s ∈ Icc 0 T) (z : PhasePoint) :
    RoughLeg (Icc 0 T) F.base.E 0 where
  x := fun u => (F.toDensity.move s u z).1
  v := fun u => (F.toDensity.move s u z).2
  continuous_x := (F.toDensity.curve_cont s z).fst.continuousOn
  continuous_v := (F.toDensity.curve_cont s z).snd.continuousOn
  field_integrable := fun _ ht _ hu =>
    ((F.base.hE_cont.comp (continuousOn_id.prodMk
      (F.toDensity.curve_cont s z).fst.continuousOn)
      (fun _ h => ⟨uIcc_subset_Icc ht hu h,trivial⟩))).intervalIntegrable
  x_equation := fun _ ht _ hu => F.toDensity.pos_step hs ht hu z
  v_equation := by
    intro t ht u hu
    simp only [Pi.zero_apply,add_zero]
    refine (F.toDensity.vel_step hs ht hu z).trans (intervalIntegral.integral_congr ?_)
    intro r hr
    change selfField F.f r _ = RoughFieldData.extend T (selfField F.f) r _
    simp only [RoughFieldData.extend,uIcc_subset_Icc ht hu hr,↓reduceIte]

def error (L : ℝ) := 4 * Real.exp (1+L) + 1

lemma transfer (ph : Actual F.base P) (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁)
    (hb : b ∈ uIcc s t) (hp : 0 < H) (dp : 0 ≤ D)
    (coarse : ∀ u ∈ uIcc s t, ‖∫ w in u..b, charge F.base P i w‖ ≤ D / H)
    (fine : ∀ u ∈ uIcc s t, H < |u-s| → ‖∫ w in u..b, charge F.base P i w‖ ≤ D)
    (last : ‖∫ w in t..b, charge F.base P i w‖ ≤ D)
    (start : ‖P.x i s-z.1‖ + ‖P.v i s+(∫ w in s..b, charge F.base P i w)-z.2‖ ≤ D) :
    ‖history P t i - F.toDensity.move s t z‖ ≤ error F.base.L0 * D := by
  have sub := uIcc_subset_Icc hs ht
  have up : Icc 0 P.t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ph.stop
  have hi := ((charge_cont ph i).mono sub).integrableOn_compact (μ:=volume) isCompact_Icc
  have l := F.base.hL0
  have d := Jump.corrected (τ:=s) hp.le l (div_nonneg dp hp.le) dp
    ((leg ph i).restrict sub) ((guide F (up hs) z).restrict (sub.trans up)) hb hi
    (fun _ _ => F.base.hE_lip_global _) (fun u h _ => coarse u h)
    (fun u h a => (fine u h a).trans_eq (div_mul_cancel₀ D hp.ne').symm)
    (by change ‖P.x i s-(F.toDensity.move s s z).1‖ +
          ‖P.v i s+(∫ w in s..b, charge F.base P i w)-(F.toDensity.move s s z).2‖ ≤ D
        rw [F.toDensity.move_self (up hs)];exact start)
  rw [div_mul_cancel₀ _ hp.ne'] at d
  have h₁ := ph.stop.trans F.base.hT_le_one
  have time : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [ht.2,hs.1]⟩
  have k : (D + D*(|t-s|+2)) * Real.exp (|t-s| *(1+F.base.L0)) ≤
      4*Real.exp (1+F.base.L0)*D := by
    apply le_trans _ (le_of_eq (show (D+D*(1+2))*Real.exp (1*(1+F.base.L0)) =
      4*Real.exp (1+F.base.L0)*D by ring_nf))
    gcongr
  have g := d.trans k
  let y := F.toDensity.move s t z
  change ‖P.x i t-y.1‖ + ‖P.v i t+(∫ w in t..b, charge F.base P i w)-y.2‖ ≤ _ at g
  rw [error,add_mul,one_mul]
  refine max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans g |>.trans
    (le_add_of_nonneg_right dp)) ?_
  have e := norm_sub_le (P.v i t+(∫ w in t..b, charge F.base P i w)-y.2)
    (∫ w in t..b, charge F.base P i w)
  conv_lhs at e => rw [add_sub_right_comm,add_sub_cancel_right]
  exact e.trans (add_le_add ((le_add_of_nonneg_left (norm_nonneg _)).trans g) last)

end
end CoulombR12.SignedFlight
